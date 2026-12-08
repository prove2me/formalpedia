-- Prove2me | Theorems.hex_5f.hex_fa.Thm_L1HamSim_corollary_9_prime
-- name    : L1HamSim.corollary_9_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:21.820591+00:00
-- url     : https://prove2.me/theorems/5ffa0f31-085a-5430-92ca-ff0883c3aa4c
-- title:
--   Corollary 9′ (continuous qDRIFT, LCU): accuracy $\epsilon$ with $4\lceil\|\alpha\|_{1,1}^2/\epsilon\rceil$ sampled controlled exponentials
-- statement:
--   Let $t>0$, $\epsilon>0$, and let $H(\tau)=\sum_{l=1}^L\alpha_l(\tau)H_l$, $0\le\tau\le t$, be an LCU decomposition: each $H_l$ is unitary and Hermitian, and each coefficient $\alpha_l$ is continuously differentiable on $[0,t]$ with $\alpha_l(\tau)>0$ (the paper's "$\alpha_l\ge0$ and nonzero everywhere"). Assume $H(\tau)\ne0$ on $[0,t]$ (the standing assumption of Section 2.1). Let $\|\alpha\|_{1,1}=\int_0^t\sum_l\alpha_l(\tau)d\tau$ and $r=4\lceil\|\alpha\|_{1,1}^2/\epsilon\rceil$. Then
--
--   1. (Eq. (105)) $\|H\|_{\infty,1,1}=\int_0^t\sum_l\|\alpha_l(\tau)H_l\|_\infty d\tau=\|\alpha\|_{1,1}$;
--   2. there is a division $0=t_0<t_1<\cdots<t_r=t$ such that
--   $$\Bigl\|\mathcal E(t,0)-\mathcal U(t_r,t_{r-1})\circ\cdots\circ\mathcal U(t_1,t_0)\Bigr\|_\diamond\le\epsilon,$$
--   where each segment channel $\mathcal U(b,a)(\rho)=\sum_l\int_a^bd\tau\,\frac{\alpha_l(\tau)}{\theta}e^{-i\theta H_l}\rho\,e^{i\theta H_l}$, $\theta=\int_a^b\sum_k\alpha_k$, samples $(l,\tau)$ with density $p_l(\tau)\propto\alpha_l(\tau)$ and applies a single controlled exponential $e^{-i\theta H_l}$.
--
--   With $g_e$ gates per controlled exponential (Section 2.3) and free classical sampling, the simulation thus uses $r\,g_e=4\lceil\|\alpha\|_{1,1}^2/\epsilon\rceil g_e$ gates, which is the gate complexity (104).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - reading: 'can be simulated for time τ ∈ [0,t] with accuracy ϵ with gate complexity 4⌈‖α‖²_{1,1}/ϵ⌉ g_e, assuming p_l(τ) := α_l(τ)/‖α‖_{1,1} can be efficiently sampled' → (105) together with: for r = 4⌈A²/ε⌉₊ there is a division 0 = t_0 < ⋯ < t_r = t whose r LCU continuous qDRIFT segment channels (each one sampled e^{−iθH_l}) compose to diamond error ≤ ε; reason: the paper's cost model (Section 2.3, p. 8) charges g_e per controlled e^{−iτH_l} and nothing for sampling; the proof applies Theorem 7′ with r = 4⌈‖α‖²_{1,1}/ϵ⌉ segments, one exponential each, so the gate count is r·g_e; no gate model is introduced
--   - reading: sampling p_l(τ) := α_l(τ)/‖α‖_{1,1} → in segment [t_j,t_{j+1}] the density α_l(τ)/∫_{t_j}^{t_{j+1}}Σ_kα_k and θ = ∫_{t_j}^{t_{j+1}}Σ_kα_k; reason: this is the LC sampler of Theorem 7′ for H_l(τ) = α_l(τ)H_l on each segment (p_l = α_l‖H_l‖/Σ, ‖H_l‖_∞ = 1, H_l(τ)/p_l(τ) = θH_l), as the proof 'follows from Theorem 7′' requires
--   - encoding: α_l(τ) ≥ 0, continuously differentiable and nonzero everywhere (Eq. (20)) → ContDiffOn ℝ 1 (α l) [0,t] and 0 < α l τ on [0,t]; reason: '≥ 0 and nonzero' is '> 0'
--   - reading: no hypothesis H(τ) ≠ 0 printed in the corollary → ∀ τ ∈ [0,t], Σ_l α_l(τ)H_l ≠ 0; reason: H(τ) ≠ 0 is the standing assumption of Section 2.1 (p. 5) and a hypothesis of Theorem 7′, from which the corollary follows; it also forces n ≥ 1, without which ‖H_l‖_∞ = 1 and (105) fail
--   - reading: t and ϵ unconstrained → 0 < t, 0 < ε; reason: ϵ is an accuracy; at t = 0 the qDRIFT channels are undefined (0/0), as for Theorem 7′
--   - encoding: ⌈‖α‖²_{1,1}/ϵ⌉ (Eq. (104); the text layer drops the ceiling) → Nat.ceil (A^2/ε); reason: ceiling read from the page image; A²/ε ≥ 0, so Nat.ceil is the ceiling
--   - reading: Π_{j=0}^{r−1} U(t_{j+1},t_j) (order of the product of non-commuting maps not specified) → segComp U ts = U(t_r,t_{r−1}) ∘ ⋯ ∘ U(t_1,t_0), the segment [t_0,t_1] applied first; reason: this is the time order of the evolution and the order in which the telescoping (75) compares the product with ℰ(t,0) = ℰ(t_r,t_{r−1}) ∘ ⋯ ∘ ℰ(t_1,t_0)
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Corollary 9′, p. 24

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

/-- Corollary 9′ (Continuous qDRIFT algorithm with L1-norm scaling (LCU)), arXiv:1906.07115v2,
p. 24, Eqs. (104)-(105). Let `t > 0`, `ϵ > 0`, and `H(τ) = Σ_{l=1}^L α_l(τ) H_l`, `0 ≤ τ ≤ t`, with
each `H_l` unitary and Hermitian, each `α_l` continuously differentiable and positive (`≥ 0` and
nonzero) on `[0, t]`, and `H(τ) ≠ 0` (Section 2.1). Let `‖α‖_{1,1} = ∫_0^t Σ_l α_l(τ) dτ` and
`r = 4 ⌈‖α‖_{1,1}² / ϵ⌉`. Then (105) `‖H‖_{∞,1,1} = ‖α‖_{1,1}`, and there is a division
`0 = t_0 < ⋯ < t_r = t` such that the composition of the `r` LCU continuous qDRIFT segment
channels (each sampling `p_l(τ) ∝ α_l(τ)` and applying one controlled-exponential
`e^{−iθH_l}`) simulates `ℰ(t, 0)` with diamond-norm error at most `ϵ`: the gate count is
`r · g_e = 4 ⌈‖α‖_{1,1}² / ϵ⌉ g_e`. -/
theorem corollary_9_prime {n L : ℕ} (Hu : Fin L → Mat n)
    (hU : ∀ l, Hu l ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hHu : ∀ l, (Hu l).IsHermitian)
    (α : Fin L → ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hα : ∀ l, ContDiffOn ℝ 1 (α l) (Set.Icc 0 t))
    (hαpos : ∀ l, ∀ τ ∈ Set.Icc 0 t, 0 < α l τ)
    (hHne : ∀ τ ∈ Set.Icc 0 t, ∑ l, α l τ • Hu l ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    let A : ℝ := ∫ τ in (0 : ℝ)..t, ∑ l, α l τ
    let r : ℕ := 4 * ⌈A ^ 2 / ε⌉₊
    (∫ τ in (0 : ℝ)..t, ∑ l, specNorm (α l τ • Hu l)) = A ∧
    ∃ ts : Fin (r + 1) → ℝ, StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last r) = t ∧
      RandomDimReduction.Channel.diamond
          (fun ρ => evolChannel (fun τ => ∑ l, α l τ • Hu l) t 0 ρ -
            segComp (lcuChannel α Hu) ts ρ) ≤
        ENNReal.ofReal ε := by sorry

end L1HamSim
