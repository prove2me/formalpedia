-- Prove2me | Theorems.hex_b6.hex_f8.Thm_OneBitRenyi_lemma_6_1
-- name    : OneBitRenyi.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:04.463025+00:00
-- url     : https://prove2.me/theorems/b6f81e0b-969a-567e-a111-203b8a5b42fc
-- title:
--   Lemma 6.1 — uniform transfer $\Gamma_n\to\Gamma_\infty$ and finite-set linear independence (deterministic and in probability)
-- statement:
--   Fix $K\ge2$, a discrete group $G$ and $s_1,\dots,s_K\in G$. Let $\Gamma_n$, $\Gamma_\infty$ be the quadratic radii (76), (77).
--
--   (i) If unitary representations $\pi_n:G\to U(m_n)$ strongly converge to $\lambda_G$, then $\Gamma_n\to\Gamma_\infty$. If random unitary representations $\pi'_n$ on probability spaces $(\Omega_n,P_n)$ strongly converge in probability to $\lambda_G$, then $\Gamma_n\to\Gamma_\infty$ in probability.
--
--   (ii) Let $T\subset G$ be a fixed finite set of distinct elements. In the deterministic case, $(\pi_n(g))_{g\in T}$ is linearly independent for all sufficiently large $n$. In the random case, $P_n[(\pi'_n(g))_{g\in T}\text{ linearly independent}]\to1$.
--
--   Differences from the source:
--   - encoding: “assume … strongly converges” for the deterministic and the random sequence → both families as parameters, each hypothesis as an implication in front of its own conclusions; reason: same four statements
--   - encoding: $\Pr$ and convergence in probability → outer measure; $\forall\delta>0$, $P_n(|\Gamma_n-\Gamma_\infty|>\delta)\to0$; reason: no measurability side condition
--   - encoding: $n\ge1$ → `n : ℕ` from $0$; reason: only limits are asserted
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 6.1, p. 21

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace OneBitRenyi

/-- **Lemma 6.1** (uniform transfer and finite-set linear independence), arXiv:2609.18747v1,
pp. 21–22. Fix `K ≥ 2`, a discrete group `G` and `s_1, …, s_K ∈ G`; `Γ_n` and `Γ_∞` are the
quadratic radii (76), (77) of the tuple in `π_n` and in `λ_G`.
(i) If the unitary representations `π_n : G → U(m_n)` strongly converge to `λ_G`, then
`Γ_n → Γ_∞`; if the random unitary representations `π'_n(ω)` on probability spaces `(Ω_n, P_n)`
strongly converge in probability to `λ_G`, then `Γ_n → Γ_∞` in probability.
(ii) For every fixed finite set `T ⊂ G` of distinct elements, in the deterministic case
`(π_n(g))_{g ∈ T}` is linearly independent for all sufficiently large `n`; in the random case
`P_n[(π'_n(g))_{g ∈ T} is linearly independent] → 1`. Probabilities of events are outer measures. -/
theorem lemma_6_1 {Γ : Type*} [Group Γ] [DecidableEq Γ] (K : ℕ) (hK : 2 ≤ K) (s : Fin K → Γ)
    (m : ℕ → ℕ) (π : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (m' : ℕ → ℕ)
    (π' : ∀ n, Ω n → Γ →* Matrix.unitaryGroup (Fin (m' n)) ℂ) :
    (StronglyConverges (fun n g => (π n g).1) →
      Tendsto (fun n => gammaRep (fun g => (π n g).1) s) atTop (𝓝 (gammaReg s)) ∧
      ∀ T : Finset Γ, ∀ᶠ n in atTop, LinearIndependent ℂ (fun g : T => (π n g).1)) ∧
    (StronglyConvergesInProb P (fun n ω g => (π' n ω g).1) →
      (∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => P n {ω | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|}) atTop (𝓝 0)) ∧
      ∀ T : Finset Γ, Tendsto
        (fun n => P n {ω | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}) atTop (𝓝 1)) := by sorry

end OneBitRenyi
