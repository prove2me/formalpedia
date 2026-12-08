-- Prove2me | Theorems.hex_52.hex_8b.Thm_ApproxHolevo_theorem_III_16
-- name    : ApproxHolevo.theorem_III_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:17.326017+00:00
-- url     : https://prove2.me/theorems/528b4176-fbcc-5813-b91b-7f549de4256e
-- title:
--   Theorem III.16 (corrected: $\sigma\to\tau$ in the third inequality): outer bound on the dynamic capacity region of an $\varepsilon$-close-Hadamard channel
-- statement:
--   Let $\mathcal N:A'\to B$ be an $\varepsilon$-close-Hadamard channel, i.e. there is a Hadamard channel $\mathcal M:A'\to B$ with $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$, $\varepsilon\in[0,1]$, and let $E$ be an environment into which both $\mathcal N$ and $\mathcal M$ have Stinespring dilations. Then the dynamic capacity region $\mathcal C_{CQE}(\mathcal N)$ (formula (17)) is contained in
--   $$\mathcal C^{(1)}_{CQE}(\mathcal M,\varepsilon)=\overline{\bigcup_\tau\mathcal C^{(1)}_{CQE}(\mathcal M,\tau,\varepsilon)},$$
--   where $\mathcal C^{(1)}_{CQE}(\mathcal M,\tau,\varepsilon)$ is the set of rates $(C,Q,E)$ with
--   $$C+2Q\le I(AX;B)_\tau+f_1(\varepsilon),\quad Q+E\le I(A\rangle BX)_\tau+f_2(\varepsilon),\quad C+Q+E\le I(X;B)_\tau+I(A\rangle BX)_\tau+f_2(\varepsilon),$$
--   $f_1(\varepsilon)=2\varepsilon\log|B|+g(\varepsilon)$, $f_2(\varepsilon)=2\varepsilon\log|B|+g(\varepsilon)+2\sqrt{2\varepsilon}\log|E|+g(\sqrt{2\varepsilon})$, and $\tau_{XAB}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes\mathcal M_{A'\to B}(\varphi^x_{AA'})$ ranges over cq states with pure $\varphi^x$.
--
--   Differences from the source:
--   - correction: third inequality C + Q + E ≤ I(X;B)_τ + I(A⟩BX)_σ + f₂(ε) → C + Q + E ≤ I(X;B)_τ + I(A⟩BX)_τ + f₂(ε); reason: σ is the state of Theorem III.15 for N, while every other quantity of C^(1)_CQE(M, τ, ε) refers to τ; the proof’s last display (p. 13) bounds the term by I(X̃Z; B̃)_ω + I(A⟩BX̃Z)_ω for one M-state ω of the τ-form
--   - reading: |E| in f₂, never pinned down → any finite E into which both N and M have Stinespring dilations (hypotheses VN, VM); reason: the proof (p. 11) uses dilations U^N, U^M with a common environment E, available for every such E by continuity of the Stinespring representation [53]; the smallest admissible |E| is the strongest case
--   - reading: g defined on [0, 1] (Eq. (8)) but evaluated at √(2ε) ≤ √2 → formula (8) at √(2ε) for all ε ∈ [0, 1]; reason: the theorem is stated for every ε ∈ [0, 1] (Definition III.9) and the formula is the one the proof uses
--   - encoding: C_CQE(N), the dynamic capacity region → formula (17) of the quoted Theorem III.15, taken as the definition; reason: the paper uses (17) as the region; operational codes are not formalized
--   - encoding: cq states with arbitrary finite alphabets X, inputs on A′^k with reference A^k ≅ A′^k for N^{⊗k}, rate triples → alphabets Fin m for every m, reference = a copy of the input type, rates in ℝ × ℝ × ℝ with the product topology; reason: same states and regions
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Theorem III.16, p. 11

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard
import Definitions.hex_1e.hex_38.Def_ApproxHolevo_DynRegion

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Theorem III.16**, arXiv:1709.01111v3, p. 11. Let `N : A' → B` be an `ε`-close-Hadamard
channel: there is a Hadamard channel `M : A' → B` with `½‖N − M‖⋄ ≤ ε` (`ε ∈ [0, 1]`). Then the
dynamic capacity region `C_CQE(N)` (formula (17)) is contained in
`C^(1)_CQE(M, ε) = closure (⋃_τ C^(1)_CQE(M, τ, ε))`, where `C^(1)_CQE(M, τ, ε)` is the set of
rates `(C, Q, E)` with `C + 2Q ≤ I(AX;B)_τ + f₁(ε)`, `Q + E ≤ I(A⟩BX)_τ + f₂(ε)`,
`C + Q + E ≤ I(X;B)_τ + I(A⟩BX)_τ + f₂(ε)`, `f₁(ε) = 2ε log|B| + g(ε)`,
`f₂(ε) = 2ε log|B| + g(ε) + 2√(2ε) log|E| + g(√(2ε))`, for the cq states
`τ_{XAB} = ∑ₓ p_X(x)|x⟩⟨x|_X ⊗ M_{A'→B}(φˣ_{AA'})` with pure `φˣ`. Here `E` is any environment
into which both `N` and `M` admit Stinespring dilations. -/
theorem theorem_III_16 {A' B E : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (N M : Matrix A' A' ℂ → Matrix B B ℂ) (hN : IsChannel N) (hM : IsHadamard M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hclose : (1 / 2 : ℝ) * dnorm (N - M) ≤ ε)
    (VN VM : Matrix (B × E) A' ℂ) (hVN : IsStinespring VN N) (hVM : IsStinespring VM M) :
    dynRegion N ⊆ approxRegion M (Fintype.card B) (Fintype.card E) ε := by sorry

end ApproxHolevo
