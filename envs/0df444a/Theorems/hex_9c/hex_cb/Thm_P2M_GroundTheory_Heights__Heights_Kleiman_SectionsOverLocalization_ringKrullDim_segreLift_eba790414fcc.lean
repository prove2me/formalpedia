-- Prove2me | Theorems.hex_9c.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:54.848083+00:00
-- url     : https://prove2.me/theorems/9ccb857d-8840-53f0-a248-6216d885ead4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim segre Lift eba790414fcc: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim segre Lift eba790414fcc construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim segre Lift eba790414fcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L80-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L80-L109

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
open Algebra

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc [∀ k, Fintype (ι k)] [DecidableEq K] (W : Ideal (MRing ι F))
    [W.IsPrime] (hrel : IsRelevant W) :
    ringKrullDim (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W)) =
      ringKrullDim (MRing ι F ⧸ W) + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ringKrullDim_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc
