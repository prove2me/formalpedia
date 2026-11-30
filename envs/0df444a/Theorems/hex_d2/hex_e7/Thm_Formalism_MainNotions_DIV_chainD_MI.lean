-- Prove2me | Theorems.hex_d2.hex_e7.Thm_Formalism_MainNotions_DIV_chainD_MI
-- name    : Formalism.MainNotions.DIV.chainD_MI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:20:01.010749+00:00
-- url     : https://prove2.me/theorems/d2e7006f-b99b-59c3-9c21-b03ea397bfef
-- title:
--   DIV: chain D MI
-- statement:
--   The DIV construction uses the chain D MI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1054-L1062
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1054-L1062

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.DIV.chainD_MI (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.Loc (Fm.D x i) (Fm.ex x hx i).th) (CH : ℝ)
    (p0 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.UnfoldingScalarUnitary (XF x hx i))
    (WF : Formalism.MainNotions.InnerProductFormulaField.LocCF Fm XF) (S6 : Formalism.MainNotions.InnerProductFormulaField.RealConstantFamily Fm XF WF)
    (a6 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.RealConstantHypotheses (WF x hx i)) (SMI : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneFamily Fm XF)
    (Sc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.MultiplicityOneConditionalStatement (XF x hx i))
    (Sr : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.MultiplicityOneBlocks (XF x hx i)) :
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing (Fm.D x i) (Fm.ex x hx i).th (XF x hx i) ∧
      Formalism.MainNotions.ZetaProductPairs.MultiplicityOneExplicit (XF x hx i) ∧ RowsMultiplicityClosed (XF x hx i) := by sorry
