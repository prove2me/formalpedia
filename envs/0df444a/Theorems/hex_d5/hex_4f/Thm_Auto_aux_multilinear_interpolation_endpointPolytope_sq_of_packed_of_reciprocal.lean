-- Prove2me | Theorems.hex_d5.hex_4f.Thm_Auto_aux_multilinear_interpolation_endpointPolytope_sq_of_packed_of_reciprocal
-- name    : Auto.aux_multilinear_interpolation_endpointPolytope_sq_of_packed_of_reciprocal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:57.775492+00:00
-- url     : https://prove2.me/theorems/d54f8b75-e00d-46ac-81a8-46d93b0b6670
-- title:
--   Auto: aux multilinear interpolation endpoint Polytope sq of packed of reciprocal
-- statement:
--   A convenience form of the packed endpoint-polytope bridge.  The explicit reciprocal
--   identity for the endpoint exponents supplies both the box condition and the exponent rewrite
--   required by `multilinear_interpolation_convexHull_Lp_sq`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4966-L4994
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4966-L4994

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_multilinear_interpolation_endpointPolytope_sq_of_packed_of_reciprocal
    {m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    (p : Fin (m + 1) → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hptop : ∀ i, p i ≠ ∞)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope (m + 1))
    (B : MultilinearMap ℂ (fun _ : Fin (m + 1) ↦ SimpleFunc X ℂ) (Lp ℂ 2 ν))
    (D : ℝ) (hD : 0 < D)
    (hreciprocal : ∀ i : Fin (m + 1),
      ((mainEndpointExponent (m + 1) i)⁻¹).toReal =
        endpointReciprocalVector (m + 1) i)
    (hendpoint : ∀ (π : Equiv.Perm (Fin (m + 1)))
        (g : Fin (m + 1) → SimpleFunc X ℂ),
      (∀ i, Integrable (g i : X → ℂ) μ) →
        ‖B g‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
          eLpNorm (g i : X → ℂ) (mainEndpointExponent (m + 1) (π i)) μ ^ 2)
    (hzero : ∀ (u : Fin (m + 1) → ℝ), (∀ i, 0 < u i ∧ u i ≤ 1) →
      ∀ (g : Fin (m + 1) → SimpleFunc X ℂ) (i : Fin (m + 1)),
        eLpNorm (g i : X → ℂ) (Auto.multilinearExponentOfReciprocal u i) μ = 0 →
          ‖B g‖ₑ = 0)
    (g : Fin (m + 1) → SimpleFunc X ℂ)
    (hg : ∀ i, Integrable (g i : X → ℂ) μ) :
    ‖B g‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
      eLpNorm (g i : X → ℂ) (p i) μ ^ 2 := by sorry
