-- Prove2me | Theorems.hex_9d.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_residue_operator_at_first
-- name    : Formalism.FourierDecayAlt.P.Dx1.LZ.residue_operator_at_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:17.024952+00:00
-- url     : https://prove2.me/theorems/9dc89c3e-012a-57cd-8e0b-8bf46932d162
-- title:
--   LZ: residue operator at first
-- statement:
--   The LZ construction uses the residue operator at first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L445-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L445-L456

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}

theorem Formalism.FourierDecayAlt.P.Dx1.LZ.residue_operator_at_first (hQ : ∀ Y a b, Z0 (QQ Y a b)) :
    ∀ (w : List (Wd.Letter ℂ S)), Wd.Good w → ∀ F : X,
      ap (RRop QQ w Wd.e1 Wd.e1) F = w.reverse.foldr (fun l H => ap (QQ l.pt 0 0) H) F
  := by sorry
