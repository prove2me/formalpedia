-- Prove2me | Theorems.hex_7a.hex_de.Thm_DeGiorgi_weighted_caccioppoli_of_supersolution
-- name    : DeGiorgi.weighted_caccioppoli_of_supersolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:10:40.50158+00:00
-- url     : https://prove2.me/theorems/7ade8504-234a-5ad6-9a39-79041b4fb9b8
-- title:
--   De Giorgi: weighted caccioppoli of supersolution
-- statement:
--   Weighted Caccioppoli inequality for supersolutions.
--
--   For `u > 0` a supersolution on `Ω`, `Ψ` smooth with `Ψ(0) = 0`, bounded derivative,
--   and `Ψ(u) ≥ 0`, and `φ` a smooth cutoff with compact support in `Ω`:
--
--     `∫ φ² Ψ'(u) ⟨A∇u,∇u⟩ ≤ 4Λ ∫ |∇φ|² Ψ(u)²/Ψ'(u)`
--
--   where the ratio `Ψ²/Ψ'` is understood to be 0 where `Ψ' = 0`.
--
--   The proof uses the supersolution inequality `0 ≤ ∫⟨A∇u, ∇(φ²Ψ(u))⟩`,
--   expanded via `bilinFormIntegrand_mul_smooth_eq` into principal + cross terms,
--   then the cross term is absorbed via AM-GM.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/Caccioppoli.lean#L45-L460
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/Caccioppoli.lean#L45-L460

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_e2.hex_9b.Def_DeGiorgi_Supersolutions_Caccioppoli
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 800000

theorem DeGiorgi.weighted_caccioppoli_of_supersolution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u φ : E → ℝ}
    (A : NormalizedEllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hsuper : IsSupersolution A.1 u)
    (Ψ : ℝ → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨ_zero : Ψ 0 = 0)
    (hΨ_bdd : ∃ M, ∀ t, |deriv Ψ t| ≤ M)
    (hΨ_nonneg : ∀ x ∈ Ω, 0 ≤ Ψ (u x))
    (hΨ'_nonpos : ∀ x ∈ Ω, deriv Ψ (u x) ≤ 0)
    (hΨ_zero_of_deriv_zero : ∀ x ∈ Ω, deriv Ψ (u x) = 0 → Ψ (u x) = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {Cφ : ℝ} (hCφ : 0 ≤ Cφ)
    (hφ_bound : ∀ x, |φ x| ≤ 1)
    (hφ_grad_bound : ∀ x, ‖fderiv ℝ φ x‖ ≤ Cφ)
    (hφ_support : tsupport φ ⊆ Ω)
    (hratio_int :
      Integrable
        (fun x => ‖fderiv ℝ φ x‖ ^ 2 *
          (if deriv Ψ (u x) = 0 then 0
           else Ψ (u x) ^ 2 / (-deriv Ψ (u x))))
        (volume.restrict Ω))
    (hφ_memH01 : MemH01 (fun x => φ x ^ 2 * Ψ (u x)) Ω) :
    -- |Principal term| ≤ 4Λ · gradient term
    -- Here |Ψ'| = -Ψ' since Ψ' ≤ 0.
    ∫ x in Ω, φ x ^ 2 * (-deriv Ψ (u x)) *
        bilinFormIntegrandOfCoeff A.1 hu hu x ∂volume ≤
      4 * A.1.Λ * ∫ x in Ω, ‖fderiv ℝ φ x‖ ^ 2 *
        (if deriv Ψ (u x) = 0 then 0
         else Ψ (u x) ^ 2 / (-deriv Ψ (u x))) ∂volume := by sorry
