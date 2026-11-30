-- Prove2me | Theorems.hex_7c.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:06.54561+00:00
-- url     : https://prove2.me/theorems/7cef1e71-5ffe-5a74-bc1d-146d79edbfd5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves hyps e15dd6bc43ab: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves hyps e15dd6bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves hyps e15dd6bc43ab construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves hyps e15dd6bc43ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BaseComap.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BaseComap.lean#L30-L41

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∧
      NumbersDVR.IsMultiProjPrime (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) ∧
      relDim (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) = ((1 : ℕ) : WithBot (WithTop ℤ)) ∧
      baseComap F () (Equiv.refl (Fin (1 + 1))) (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) = ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurves».«hyps» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab
