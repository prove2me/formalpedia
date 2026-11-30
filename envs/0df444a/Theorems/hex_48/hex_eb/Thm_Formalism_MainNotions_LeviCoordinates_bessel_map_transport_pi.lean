-- Prove2me | Theorems.hex_48.hex_eb.Thm_Formalism_MainNotions_LeviCoordinates_bessel_map_transport_pi
-- name    : Formalism.MainNotions.LeviCoordinates.bessel_map_transport_pi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:10.142375+00:00
-- url     : https://prove2.me/theorems/48ebc625-6108-53c5-ac04-4a46f594dde9
-- title:
--   Levi Coordinates: bessel map transport pi
-- statement:
--   The Levi Coordinates construction uses the bessel map transport pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L132-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L132-L154

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

theorem Formalism.MainNotions.LeviCoordinates.bessel_map_transport_pi (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) {Vp Vp' : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
    [NormedAddCommGroup Vp'] [InnerProductSpace ℂ Vp'] (z : Fin (2 * r + k + 1) → ℂ) (ψ : CayleySignature.Mat k r → ℂ)
    (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)) (π' : CayleySignature.Mat k r → (Vp' →L[ℂ] Vp')) (A : Vp ≃ₗᵢ[ℂ] Vp')
    (hA : ∀ h ∈ Formalism.QuantumDeterminants.UWset k r z, ∀ x, A (π h x) = π' h (A x)) (B : H → Vp) (N : ℕ)
    (hB : IsBesselMapSm z ψ σ π B) (hO : HasOrdLe k r N σ B) (hne : ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0) :
    IsBesselMapSm z ψ σ π' (fun x => A (B x)) ∧ HasOrdLe k r N σ (fun x => A (B x)) ∧
      ∃ x ∈ smoothVecs (k := k) (r := r) σ, A (B x) ≠ 0 := by sorry
