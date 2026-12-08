-- Prove2me | Theorems.hex_ab.hex_e9.Thm_L1HamSim_theorem_7
-- name    : L1HamSim.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:50.006878+00:00
-- url     : https://prove2.me/theorems/abe95d31-38cf-5128-9888-98c2a71d68a5
-- title:
--   Theorem 7 (continuous qDRIFT, long time): a division with $\|\mathcal E(t,0)-\prod_j\mathcal U(t_{j+1},t_j)\|_\diamond\le4\|H\|_{\infty,1}^2/r$
-- statement:
--   Let $t>0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous except at finitely many points (and Bochner-integrable on $[0,t]$) and nonzero everywhere; let $\|H\|_{\infty,1}=\int_0^t\|H(\tau)\|_\infty d\tau$ and $\mathcal E(t,0)(\rho)=E(t,0)\rho E(t,0)^\dagger$. For $a<b$ let $\mathcal U(b,a)$ be the continuous qDRIFT channel (70) on $[a,b]$, $\mathcal U(b,a)(\rho)=\int_a^bd\tau\,p(\tau)e^{-iH(\tau)/p(\tau)}\rho\,e^{iH(\tau)/p(\tau)}$, $p(\tau)=\|H(\tau)\|_\infty/\int_a^b\|H\|_\infty$. Then:
--
--   1. (71) for every positive integer $r$ there is a division $0=t_0<t_1<\cdots<t_r=t$ with
--   $$\Bigl\|\mathcal E(t,0)-\mathcal U(t_r,t_{r-1})\circ\cdots\circ\mathcal U(t_1,t_0)\Bigr\|_\diamond\le\frac{4\|H\|_{\infty,1}^2}{r};$$
--   2. (72) for every $\epsilon>0$ and every $r\ge4\lceil\|H\|_{\infty,1}^2/\epsilon\rceil$ there is such a division with error at most $\epsilon$.
--
--   $\|\cdot\|_\diamond$ is the unhalved diamond norm (17).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - reading: t unconstrained ('defined for 0 ≤ τ ≤ t') → 0 < t; reason: at t = 0, ‖H‖_{∞,1} = 0, p(τ) = 0/0 is undefined, and an integral over [0,0] makes the qDRIFT channel the zero map, so the printed bound would compare the identity channel with 0; 'p(τ) is a probability density' (p. 14) presupposes a nondegenerate interval
--   - reading: continuous except at a finite number of points → PiecewiseContinuousOn H 0 t (continuous on [0,t] minus a finite set) together with IntervalIntegrable H on [0,t]; reason: a function continuous off a finite set may have a non-integrable singularity, in which case E(t,0) (Eqs. (1), (5)) and ‖H‖_{∞,1} are undefined; the added integrability excludes exactly those cases; for such H it is equivalent to integrability of ‖H(·)‖_∞, and every bounded piecewise-continuous H satisfies it (Section 6, p. 32: continuous qDRIFT needs only Lebesgue integrability)
--   - encoding: for any positive integer r → ∀ r : ℕ, 0 < r; reason: same range
--   - encoding: a division 0 = t_0 < t_1 < ⋯ < t_r = t → ts : Fin (r+1) → ℝ, StrictMono ts, ts 0 = 0, ts (Fin.last r) = t; reason: same object
--   - reading: Π_{j=0}^{r−1} U(t_{j+1},t_j) (order of the product of non-commuting maps not specified) → segComp U ts = U(t_r,t_{r−1}) ∘ ⋯ ∘ U(t_1,t_0), the segment [t_0,t_1] applied first; reason: this is the time order of the evolution and the order in which the telescoping (75) compares the product with ℰ(t,0) = ℰ(t_r,t_{r−1}) ∘ ⋯ ∘ ℰ(t_1,t_0)
--   - reading: U(t_{j+1},t_j), the channel (70) on the segment [t_j,t_{j+1}] → qdriftChannel H (ts (j+1)) (ts j), with the density normalized by the segment's own integral ∫_{t_j}^{t_{j+1}}; reason: U(b,a) is the channel with [0,t] replaced by [a,b] (p. 18: 'apply continuous qDRIFT within each [segment]'); the proof (75) applies the short-time theorem to each segment, which needs the segment's own normalization
--   - reading: 'to ensure that the simulation error is at most ϵ, it suffices to choose r ≥ 4⌈‖H‖_{∞,1}²/ϵ⌉' ((72)) → ∀ ε > 0, ∀ r : ℕ, 4 * ⌈A^2/ε⌉₊ ≤ r → ∃ division with diamond error ≤ ε; reason: ϵ is an accuracy, so positive; ⌈·⌉₊ (Nat.ceil) is the ceiling on the nonnegative A²/ϵ; the ceiling brackets of (72) are read from the page image (the text layer drops them)
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Theorem 7, p. 18

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

open MeasureTheory

/-- Theorem 7 (L1-norm error bound for continuous qDRIFT, long-time version),
arXiv:1906.07115v2, p. 18, Eqs. (71)-(72). Let `t > 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian,
nonzero everywhere, continuous except at finitely many points (and Bochner-integrable on
`[0, t]`); `‖H‖_{∞,1} = ∫_0^t ‖H(τ)‖_∞ dτ`. Then
(71) for every positive integer `r` there is a division `0 = t_0 < t_1 < ⋯ < t_r = t` with
`‖ℰ(t, 0) − U(t_r, t_{r−1}) ∘ ⋯ ∘ U(t_1, t_0)‖_⋄ ≤ 4 ‖H‖_{∞,1}² / r`, where `U(t_{j+1}, t_j)` is the
continuous qDRIFT channel of the segment `[t_j, t_{j+1}]`; and
(72) for every `ϵ > 0`, every `r ≥ 4 ⌈‖H‖_{∞,1}² / ϵ⌉` admits such a division with error `≤ ϵ`. -/
theorem theorem_7 {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0)
    (hpc : PiecewiseContinuousOn H 0 t)
    (hint : IntervalIntegrable H volume 0 t) :
    let A : ℝ := ∫ τ in (0 : ℝ)..t, specNorm (H τ)
    (∀ r : ℕ, 0 < r → ∃ ts : Fin (r + 1) → ℝ, StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last r) = t ∧
      RandomDimReduction.Channel.diamond
          (fun ρ => evolChannel H t 0 ρ - segComp (qdriftChannel H) ts ρ) ≤
        ENNReal.ofReal (4 * A ^ 2 / r)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ r : ℕ, 4 * ⌈A ^ 2 / ε⌉₊ ≤ r →
      ∃ ts : Fin (r + 1) → ℝ, StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last r) = t ∧
        RandomDimReduction.Channel.diamond
            (fun ρ => evolChannel H t 0 ρ - segComp (qdriftChannel H) ts ρ) ≤
          ENNReal.ofReal ε) := by sorry

end L1HamSim
