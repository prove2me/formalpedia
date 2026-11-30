-- Prove2me | Theorems.hex_6b.hex_75.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_plus
-- name    : Formalism.FourierDecayAlt.P.Dx1.LZ.TTop_plus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:31:43.089797+00:00
-- url     : https://prove2.me/theorems/6b757b10-3afd-447c-89bb-477628a8fa95
-- title:
--   LZ: TTop plus
-- statement:
--   The LZ construction uses the TTop plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L255-L259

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
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
variable (QQ : ℂ → Wd.M2 (Op X))

theorem Formalism.FourierDecayAlt.P.Dx1.LZ.TTop_plus (l : Wd.Letter ℂ S) (w : List (Wd.Letter ℂ S)) (Y : ℂ) (hl : l.plus = true)
    (i j : Fin 2) (x y : Wd.Ix S) :
    TTop QQ (l :: w) Y i j x y =
      ∑ m, ∑ u, TTop QQ w Y i m x u * cOp ((Wd.Rh0 l.intersection_update_fsHerm_neg_one (Y - l.pt) : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) m j u y) := by sorry
