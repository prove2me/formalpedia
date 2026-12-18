-- Prove2me | Theorems.hex_88.hex_1a.Thm_SimpleDynMech_lemma_1
-- name    : SimpleDynMech.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:36.781337+00:00
-- url     : https://prove2.me/theorems/881a8687-9da0-5c16-b8f0-0bdf0df0806d
-- title:
--   Lemma 1 — U_t is convex, the subdifferential inclusion (1) and the a.e. derivative recursion (2)
-- statement:
--   Let $M=(r_t,p_t)_{t\in[T]}$ be an anonymous, incentive-compatible mechanism in a multi-period market and $U_t$ the buyers' utilities defined by the recursion (U) with $U_{T+1}\equiv0$. For every $t\in[T]$: $U_t$ is convex on $[0,1]$; for every $v\in[0,1]$ and every $s\in\partial U_{t+1}(v)$, $\delta_t r_t(v)+(1-r_t(v))\,s\in\partial U_t(v)$, where $\partial$ is the subdifferential relative to $[0,1]$; and for Lebesgue-almost every $v\in[0,1]$, $U_t$ and $U_{t+1}$ are differentiable at $v$ and $U_t'(v)=\delta_t r_t(v)+(1-r_t(v))\,U_{t+1}'(v)$.
--
--   Differences from the source:
--   - encoding: periods t ∈ {1,…,T}, U_{T+1} ≡ 0 → periods t ∈ {0,…,T−1} (ℕ, t < T), utility M T ≡ 0; reason: Lean index base; a shift by one, same instances
--   - reading: ∂U_t(v), convexity of U_t → subdiffIcc: {s | ∀ w ∈ [0,1], U(v) + s(w − v) ≤ U(w)}; ConvexOn on [0,1]; reason: U_t is a function of the type v ∈ [0,1]; the subdifferential is relative to that interval, and (1) is stated at every v ∈ [0,1], endpoints included
--   - reading: for almost all v ∈ [0,1], d/dv U_t is well defined → for Lebesgue-a.e. v ∈ [0,1], DifferentiableAt of U_t and of U_{t+1}, with deriv; reason: the a.e. statement refers to Lebesgue measure (the proof uses a.e. differentiability of convex functions), and (2) uses d/dv U_{t+1}, whose existence is part of the claim
--   - generalization: every mechanism satisfies voluntary participation p_t(0) = 0 (standing convention, p. 10) → only IsIC M is assumed, no IsVP; reason: the proof (p. 12) uses only (U) and incentive compatibility; adding p_t(0) = 0 gives the source claim
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 1, p. 12

import Mathlib
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

namespace SimpleDynMech

open MeasureTheory Set

/-- **Lemma 1** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Lemma 1, p. 12). For an anonymous and incentive-compatible mechanism `M` with
allocation functions `r_1, …, r_T`, for all `t ∈ [T]`, `U_t` is convex and
`δ_t r_t(v) + (1 − r_t(v)) ∂U_{t+1}(v) ⊆ ∂U_t(v)` (1). Moreover, for almost all `v ∈ [0,1]`,
`d/dv U_t` is well defined and `d/dv U_t(v) = δ_t r_t(v) + (1 − r_t(v)) d/dv U_{t+1}(v)` (2).

**Formalization Note.**
* Periods are `t = 0, …, T-1`; `utility M T ≡ 0` is the paper's `U_{T+1}`.
* Convexity is on `[0,1]` (`ConvexOn ℝ (Icc 0 1)`), the domain of `U_t`.
* `∂` is the subdifferential relative to `[0,1]` (`subdiffIcc`); (1) is stated elementwise at every
  `v ∈ [0,1]`, endpoints included.
* "Almost all `v ∈ [0,1]`" is for Lebesgue measure on `[0,1]`; "`d/dv U_t` well defined" is
  `DifferentiableAt` (of `U_t` and of `U_{t+1}`, whose derivative appears in (2)), and `d/dv` is
  `deriv`. -/
theorem lemma_1 (m : Market) (M : Mechanism m) (hIC : IsIC M) :
    ∀ t < m.T,
      ConvexOn ℝ (Icc (0 : ℝ) 1) (utility M t) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ subdiffIcc (utility M (t + 1)) v,
        m.δ t * M.r t v + (1 - M.r t v) * s ∈ subdiffIcc (utility M t) v) ∧
      (∀ᵐ v ∂(volume.restrict (Icc (0 : ℝ) 1)),
        DifferentiableAt ℝ (utility M t) v ∧ DifferentiableAt ℝ (utility M (t + 1)) v ∧
          deriv (utility M t) v = m.δ t * M.r t v + (1 - M.r t v) * deriv (utility M (t + 1)) v) := by sorry

end SimpleDynMech
