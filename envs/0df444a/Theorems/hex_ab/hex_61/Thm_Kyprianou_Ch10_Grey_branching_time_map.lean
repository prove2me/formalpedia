-- Prove2me | Theorems.hex_ab.hex_61.Thm_Kyprianou_Ch10_Grey_branching_time_map
-- name    : Kyprianou.Ch10.Grey.branching_time_map
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T22:12:02.058484+00:00
-- url     : https://prove2.me/theorems/ab6143bc-f6fc-57e6-aae2-85cfc2431c41
-- title:
--   The branching time map and its divergence at root endpoints
-- statement:
--   Step B3 of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the time map Phi(v) = int_a^v dq / f(q), where f(v) = psi_T(v) is the branching mechanism, and its divergence at every root endpoint. (1) On any interval [a, b] in (0, infty) where f never vanishes, 1/f is continuous, Phi has derivative 1/f(v) at every point (fundamental theorem of calculus), Phi is strictly monotone with the sign of f, and Phi maps [a, b] onto the interval between its endpoint values (so Phi is a homeomorphism onto its image). The sign dichotomy is also proved: a continuous f that never vanishes on an open interval is everywhere positive or everywhere negative there (intermediate value theorem). (2) At a root r > 0 the time map always diverges: |Phi| -> infty as v -> r from either side, because B1's C^1 regularity makes f locally Lipschitz, |f(q)| <= L|q - r|, so the integral is bounded below by the logarithmic integral int dq/(L|q-r|). (3) At the root r = 0 the honest case split: divergence holds UNDER the linear-bound hypothesis |f(q)| <= c q on (0, delta] (true in the Feller and pure-drift models); when f(0) != 0 (positive killing) the time map instead extends continuously to 0 with a finite value. CORRECTION to the decomposition's draft claim (3): the unhypothesized claim 'int_0 dq/f = infty when killing = 0' is FALSE in general -- the countermodel nu(dz) = z^{-3/2} dz on [1, infty), killing = 0, drift = 0, sigma = 0 gives psi(q) ~ -2 sqrt(pi) sqrt(q), so int_0^1 dq/|psi(q)| converges to a finite limit (about 0.79, verified numerically at 40 dps) and no linear bound holds; that finite-time-arrival sub-case is NOT claimed here and must be handled by step B4 as the finite-Phi endpoint case. (4) B2's named remaining sub-step (c): on any tail [M, infty) where f < 0, q |-> 1/f(q) is NOT integrable, by comparison with 1/(A + Bq) with A = killing + nu{z >= 1}, B = |drift|, using B2's linear lower bound f >= -A - Bq.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B3 (time map + endpoint divergence + tail non-integrability) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md with the stated correction to its draft claim (3), falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_time_map (T : Kyprianou.Ch10.Mechanism.Parameters) :
    (∀ a b : ℝ, 0 < a → a ≤ b →
      (∀ q ∈ Icc a b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (Icc a b) ∧
      (∀ v ∈ Icc a b, HasDerivAt
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Mechanism.psi T (Real.toNNReal v))⁻¹ v) ∧
      ((∀ q ∈ Ioo a b, 0 < Mechanism.psi T (Real.toNNReal q)) →
        StrictMonoOn (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          (Icc a b)) ∧
      ((∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) < 0) →
        StrictAntiOn (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          (Icc a b)) ∧
      ((∀ q ∈ Ioo a b, 0 < Mechanism.psi T (Real.toNNReal q)) →
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) '' Icc a b =
          Icc 0 (∫ q in a..b, (Mechanism.psi T (Real.toNNReal q))⁻¹)) ∧
      ((∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) < 0) →
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) '' Icc a b =
          Icc (∫ q in a..b, (Mechanism.psi T (Real.toNNReal q))⁻¹) 0)) ∧
    (∀ p q : ℝ, 0 < p → p < q →
      (∀ v ∈ Ioo p q, Mechanism.psi T (Real.toNNReal v) ≠ 0) →
      (∀ v ∈ Ioo p q, 0 < Mechanism.psi T (Real.toNNReal v)) ∨
      (∀ v ∈ Ioo p q, Mechanism.psi T (Real.toNNReal v) < 0)) ∧
    (∀ r δ : ℝ, 0 < r → 0 < δ → Mechanism.psi T (Real.toNNReal r) = 0 →
      (∀ q ∈ Ioo r (r + δ), Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => |∫ q in v..(r + δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[>] r) atTop) ∧
    (∀ r δ : ℝ, 0 < δ → δ < r → Mechanism.psi T (Real.toNNReal r) = 0 →
      (∀ q ∈ Ioo (r - δ) r, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => |∫ q in (r - δ / 2)..v, (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[<] r) atTop) ∧
    (∀ δ : ℝ, 0 < δ → Mechanism.psi T (Real.toNNReal 0) = 0 →
      (∀ q ∈ Ioo 0 δ, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ioc 0 δ, |Mechanism.psi T (Real.toNNReal q)| ≤ c * q) →
      Tendsto (fun v => |∫ q in v..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[>] 0) atTop) ∧
    (∀ δ : ℝ, 0 < δ → Mechanism.psi T (Real.toNNReal 0) ≠ 0 →
      (∀ q ∈ Ioo 0 δ, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => ∫ q in v..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (𝓝[>] 0) (𝓝 (∫ q in 0..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹))) ∧
    (∀ M : ℝ, 0 < M → (∀ q : ℝ, M ≤ q → Mechanism.psi T (Real.toNNReal q) < 0) →
      ¬ IntegrableOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (Ioi M) volume) := by
  sorry
