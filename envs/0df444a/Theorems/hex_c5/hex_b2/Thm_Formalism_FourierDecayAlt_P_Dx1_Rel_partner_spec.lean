-- Prove2me | Theorems.hex_c5.hex_b2.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_partner_spec
-- name    : Formalism.FourierDecayAlt.P.Dx1.Rel.partner_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:28:07.604261+00:00
-- url     : https://prove2.me/theorems/c5b24992-25aa-4ffb-b556-1adb8998e607
-- title:
--   Rel: partner spec
-- statement:
--   The Rel construction uses the partner spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L1360-L1390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L1360-L1390

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.Dx1.Rel.partner_spec : ∀ (p : C.LPt) (a : ℕ), a < ptSize p →
    ptPartner p a < ptSize p ∧ ptPartner p (ptPartner p a) = a ∧
    ∀ i, ptEntry p i a = if i = ptPartner p a then ptScal p a else 0
  := by sorry
