-- Prove2me | Theorems.hex_b9.hex_0b.Thm_UnifiedStrongConverse_eq_99_wolfowitz
-- name    : UnifiedStrongConverse.eq_99_wolfowitz
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:48.40799+00:00
-- url     : https://prove2.me/theorems/b90b832a-cc1f-5c83-a7ea-44af98a0a6ca
-- title:
--   Eq. (99) — quantum Wolfowitz-like bound $F\le4V_n/(n^2[R-Q_{reg}]^2)+e^{-\frac n2[R-Q_{reg}]}$ and the strong converse when $V_n/n^2\to0$
-- statement:
--   Let $N:A'\to B$ be a channel, $Q(N^{\otimes n})$ the least upper bound of the coherent informations (71) of $N^{\otimes n}$ and $Q_{reg}(N)=\lim_nQ(N^{\otimes n})/n$ (72).
--   (a) Every $(n,R,1-F)$ code ($n\ge1$, $|S|=|A|=M$, $R=\log M/n$) with $R>Q_{reg}(N)$ satisfies
--   $$F\le\frac{4V_n}{n^2[R-Q_{reg}(N)]^2}+\exp\Big\{-\frac n2[R-Q_{reg}(N)]\Big\},$$
--   where $V_n=\mathrm{Tr}\,\rho^{AB^n}[\log\rho^{AB^n}-\log(1\otimes\rho^{B^n})]^2-[I(A\rangle B^n)_\rho]^2$ is the information variance of the code's output (the bracket of (97), so $V_n\le A^{(q)}_n$).
--   (b) Hence for every sequence of codes of rates at least $R>Q_{reg}(N)$ with $V_n/n^2\to0$, the fidelity tends to $0$ (strong converse).
--
--   Differences from the source:
--   - generalization: $A^{(q)}_n$ (97), a maximum over all channel inputs $\rho^{AA'^n}$ (reference dimension unfixed) → $V_n$, the same bracket for the code's own output $\rho^{AB^n}$; reason: $V_n\le A^{(q)}_n$ for the code's reference, so the bound implies the printed one; avoids an unbounded real supremum
--   - encoding: $Q_{reg}(N)=\lim_nQ(N^{\otimes n})/n$ with $Q$ a maximum (71) → a real $Q_{reg}$ with hypotheses: $Q_n$ is the least upper bound of the coherent informations of $N^{\otimes n}$ over all finite references, and $Q_n/n\to Q_{reg}$; reason: no `lim` or `sSup` junk value; the limit exists (superadditivity), so the hypotheses are satisfiable
--   - reading: (99) derived with $\delta=[R-Q_{reg}]/2>0$ → premise $R>Q_{reg}(N)$; reason: the section chooses $\delta>0$ (p. 13); the bound is meaningless otherwise
--   - reading: "a sufficient condition for the strong converse to hold is that $A^{(q)}_n/n^2\to0$" → for codes $C_n$ with $\log M_n/n\ge R>Q_{reg}$ and $V_n/n^2\to0$, $F_n\to0$; reason: the strong converse at rate $R$ concerns codes of rate at least $R$; with $V_n$ for $A_n^{(q)}$ as in (a)
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. IV C, Eqs. (93)-(99), p. 13

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Eq. (99)** (arXiv:1205.1712v3, Sec. IV C, p. 13): quantum Wolfowitz-like bound. Let
`Q_reg(N) = lim_n Q(N^{⊗n})/n` (72), `Q(N^{⊗n})` the supremum of coherent informations (71).
(a) Every `(n, R, 1 − F)` code (`|S| = |A| = M`, `R = log M / n`) with `R > Q_reg(N)` satisfies
`F ≤ 4V_n/(n^2[R − Q_reg(N)]^2) + exp{−(n/2)[R − Q_reg(N)]}`, `V_n` the information variance (97)
of the code's output `ρ^{AB^n}` (so `V_n ≤ A_n^(q)`).
(b) Hence (strong converse) for codes of rates at least `R > Q_reg(N)` with `V_n/n^2 → 0`, the
fidelity tends to `0`. -/
theorem eq_99_wolfowitz {a' b : Type} [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
    (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (Qn : ℕ → ℝ)
    (hQn : ∀ n, IsLUB (cohInfoSet (tensorPow N n)) (Qn n)) (Qreg : ℝ)
    (hQreg : Tendsto (fun n : ℕ => Qn n / n) atTop (𝓝 Qreg)) :
    (∀ n M : ℕ, 1 ≤ n → 1 ≤ M → ∀ C : QCode M (Fin n → a') (Fin n → b),
      Qreg < Real.log M / n → ∀ F : ℝ, F ≤ C.fidelity (tensorPow N n) →
        F ≤ 4 * cohVar (C.output (tensorPow N n)) / (n ^ 2 * (Real.log M / n - Qreg) ^ 2) +
          Real.exp (-(n / 2 * (Real.log M / n - Qreg)))) ∧
    (∀ (R : ℝ) (M : ℕ → ℕ) (C : ∀ n : ℕ, QCode (M n) (Fin n → a') (Fin n → b)),
      Qreg < R → (∀ n : ℕ, 1 ≤ n → R ≤ Real.log (M n) / n) →
      Tendsto (fun n : ℕ => cohVar ((C n).output (tensorPow N n)) / (n : ℝ) ^ 2) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (C n).fidelity (tensorPow N n)) atTop (𝓝 0)) := by sorry

end UnifiedStrongConverse
