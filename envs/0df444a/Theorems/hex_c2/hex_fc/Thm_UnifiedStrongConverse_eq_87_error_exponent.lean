-- Prove2me | Theorems.hex_c2.hex_fc.Thm_UnifiedStrongConverse_eq_87_error_exponent
-- name    : UnifiedStrongConverse.eq_87_error_exponent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:05.83037+00:00
-- url     : https://prove2.me/theorems/c2fc103d-2b0c-5a38-be12-0cc033e94237
-- title:
--   Eq. (87) — one-shot quantum error exponent $F\le\exp\{-[-sR+E_0(s,N)_\rho]\}$
-- statement:
--   For one use of any channel $N:A'\to B$ and every code with $|S|=|A|=M$ messages (rate $R=\log M$), maximally entangled $\phi^{AS}$, CPTP encoder $E^{S\to A'}$ and decoder, achieving fidelity at least $F$: for every $s\in[-1/2,0)$,
--   $$F\le\exp\{-[-sR+E_0(s,N)_\rho]\},\qquad E_0(s,N)_\rho=-\log\mathrm{Tr}\{\mathrm{Tr}_A[N(\rho^{AA'})^{1/(1+s)}]\}^{s+1},$$
--   with $\rho^{AA'}=(\mathrm{id}_A\otimes E)(\phi^{AS})$ the encoded channel input (83). The $n$-use bound is this statement for $N^{\otimes n}$.
--
--   Differences from the source:
--   - reading: "let us first assume that $n=1$" → one use of an arbitrary channel $N$, $|S|=|A|=M$, $R=\log M$; reason: the paper's one-shot statement; the $n$-use case is $N^{\otimes n}$ with rate $nR$
--   - generalization: derived from (73), which assumes $F\ge e^{-R}$ → every $F$ up to the fidelity, no hypothesis $F\ge e^{-R}$; reason: the printed (87) carries no such hypothesis; for $F<e^{-R}$ it holds since $E_0(s,N)_\rho\le-sR\le(1+s)R$ (Theorem 5 monotonicity with $g(0)=0$); it specializes to the derived case
--   - encoding: matrix powers → continuous functional calculus `mpow` (exponents $1/(1+s)$, $s+1$ positive); reason: standard; $0^t=0$ for $t>0$
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. IV B, Eqs. (81)-(83), (87), p. 12

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Eq. (87)** (arXiv:1205.1712v3, Sec. IV B, p. 12): the one-shot quantum error exponent.
For one use of any channel `N : A' → B` and every code with `|S| = |A| = M` messages
(rate `R = log M`) and fidelity at least `F`, for every `s ∈ [−1/2, 0)`:
`F ≤ exp{−[−sR + E_0(s, N)_ρ]}`, `ρ^{AA'} = (id_A ⊗ E)(φ^{AS})` and
`E_0(s, N)_ρ = −log Tr [Tr_A (N(ρ^{AA'}))^{1/(1+s)}]^{s+1}` (Eq. (83)). -/
theorem eq_87_error_exponent {a' b : Type} [Fintype a'] [DecidableEq a'] [Fintype b]
    [DecidableEq b] (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (M : ℕ) (hM : 1 ≤ M)
    (C : QCode M a' b) (F : ℝ) (hF : F ≤ C.fidelity N) (s : ℝ) (hs : s ∈ Set.Ico (-1 / 2 : ℝ) 0) :
    F ≤ Real.exp (-(-s * Real.log M + E0q s N C.input)) := by sorry

end UnifiedStrongConverse
