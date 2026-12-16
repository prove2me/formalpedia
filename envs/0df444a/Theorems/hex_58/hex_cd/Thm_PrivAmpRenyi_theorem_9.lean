-- Prove2me | Theorems.hex_58.hex_cd.Thm_PrivAmpRenyi_theorem_9
-- name    : PrivAmpRenyi.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:09.501881+00:00
-- url     : https://prove2.me/theorems/58cd297c-97ec-54d4-bccb-a72e99b2c6a0
-- title:
--   Theorem 9 — error exponent $\tfrac12((f(w)-R)/V)^2$ for privacy amplification from the Rényi bound (15)
-- statement:
--   **Theorem 9.** Let $\{\mathcal R^h:h\in\mathcal H\}$ be a 1-randomizing family of hash functions $\mathcal A\to\mathcal C$ that produce $nR$ bits at the output ($|\mathcal C|=2^{nR}$, $nR$ a natural number). Let $\rho_{AE'}$ be a CQ state — the conditional state $\rho_{A_1^nX_1^nE|\mathrm{wt}(T_1^n)=w}$, with $A=A_1^n$ the hashed classical register and $E'=X_1^nE$ the side information — and let $q=\Pr[\mathrm{wt}(T_1^n)=w]\in(0,1]$. Suppose the Rényi bound (15) holds for every $\alpha\in(1,2]$:
--   $$H_\alpha(A|E')_\rho\ge nf(w)-n\Big(\frac{\alpha-1}4\Big)V^2-\frac\alpha{\alpha-1}\log\frac1q .$$
--   If $0<f(w)-R\le\frac{V^2}2$, then
--   $$q\cdot\mathbb E_h\Big\|\mathcal R^h(\rho_{AE'})-\frac{\mathbb 1}{2^{nR}}\otimes\rho_{E'}\Big\|_1\le2\cdot2^{-nE(R)},\qquad E(R)=\frac12\Big(\frac{f(w)-R}V\Big)^2 .$$
--
--   Here $\mathcal R^h(\rho_{AE'})$ means $(\mathcal R^h\otimes\mathrm{id}_{E'})(\rho_{AE'})$, $\rho_{E'}=\operatorname{Tr}_A\rho_{AE'}$, logarithms are base 2, and $H_\alpha(A|E')_\rho$ is the optimized sandwiched Rényi entropy of Definition 1 (supremum over $\sigma\in\mathrm D(E')$).
--
--   Differences from the source:
--   - reading: the hypothesis "(15)", substituted into Theorem 8 in the text but not restated in the theorem → an explicit hypothesis, (15) for the given state and every $\alpha\in(1,2]$; reason: p. 12 "If we substitute this bound into our main theorem, we get the following" and the proof on p. 13 starts from (15) and optimizes over $\alpha\in(1,2]$
--   - generalization: the conditional state of the EAT process and $\Pr[\mathrm{wt}(T_1^n)=w]$ → any CQ density operator $\rho_{AE'}$ on finite systems and any $q\in(0,1]$ satisfying (15); reason: the theorem uses the EAT process only through (15); the source's state and probability are an instance
--   - generalization: a 1-randomizing family of hash functions (side system implicit) → a family that is 1-randomizing for the side system $E'$; reason: a weaker hypothesis, and every family randomizing for all side systems satisfies it
--   - encoding: "produce $nR$ bits at the output" → $|\mathcal C|=2^m$ with $m\in\mathbb N$ and $m=nR$; reason: the number of output bits is a natural number and $\mathbb 1/2^{nR}$ is the uniform state on $\mathcal C$
--   - encoding: $A_1^n$ and $X_1^nE$ → finite systems $A$ and $E'$; reason: $X_1^n$ is classical side information held with $E$, and the bound concerns only the joint system
--   - encoding: $\mathbb E_h\|\cdot\|_1$ and $\Pr[\mathrm{wt}(T_1^n)=w]\cdot\mathbb E_h$ → $q\cdot\sum_h p(h)\|\cdot\|_1$ in $[0,\infty]$; reason: expectation of a nonnegative quantity without summability side conditions
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Theorem 9, p. 12 (with eq. (15), p. 12)

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels
import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace PrivAmpRenyi

/-- **Theorem 9** (Dupuis, arXiv:2105.05342v2, Theorem 9, p. 12). Let `{R^h : h ∈ 𝓗}` be a
1-randomizing family of hash functions `𝒜 → 𝒞` producing `nR` bits (`|𝒞| = 2^m`, `m = nR`),
let `ρ` be the CQ state `ρ_{A₁ⁿ X₁ⁿ E | wt(T₁ⁿ) = w}` on `A ⊗ E'` (`A` the hashed classical
register `A₁ⁿ`, `E'` the side information `X₁ⁿ E`), `q = Pr[wt(T₁ⁿ) = w] ∈ (0, 1]`, and let the
Rényi bound (15) hold for every `α ∈ (1, 2]`:
`H_α(A|E')_ρ ≥ n f(w) − n ((α−1)/4) V² − (α/(α−1)) log(1/q)`.
If `0 < f(w) − R ≤ V²/2`, then
`q · 𝔼_h ‖R^h(ρ_{AE'}) − (𝟙/2^{nR}) ⊗ ρ_{E'}‖₁ ≤ 2 · 2^{−n E(R)}` with
`E(R) = ½ ((f(w) − R)/V)²`.

`R^h(ρ)` is `(R^h ⊗ id_{E'})(ρ)`, `ρ_{E'} = Tr_A ρ`, logarithms are base 2, `H_α(A|E')_ρ` is the
optimized entropy of Definition 1 (supremum over `σ ∈ D(E')`, in `EReal`), and the expectation is
`∑' h, p h * ‖·‖₁` in `ℝ≥0∞`. -/
theorem theorem_9 {A E' C : Type} [Fintype A] [DecidableEq A] [Fintype E'] [DecidableEq E']
    [Fintype C] [DecidableEq C] {H : Type*} (p : PMF H) (hash : H → A → C)
    (n m : ℕ) (R : ℝ) (hC : Fintype.card C = 2 ^ m) (hm : (m : ℝ) = n * R)
    (hrand : IsRandomizingCQ E' p hash 1)
    (ρ : Matrix (A × E') (A × E') ℂ) (hρ : IsDensity ρ) (hcq : IsCQ ρ)
    (q f V : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h15 : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q) : ℝ) : EReal) ≤
        condRenyiOpt α ρ)
    (hfR : 0 < f - R) (hfRV : f - R ≤ V ^ 2 / 2) :
    ENNReal.ofReal q *
        ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 1
          (tensorId (hashChannel (hash h)) ρ -
            ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ partialTraceA ρ))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))) := by sorry

end PrivAmpRenyi
