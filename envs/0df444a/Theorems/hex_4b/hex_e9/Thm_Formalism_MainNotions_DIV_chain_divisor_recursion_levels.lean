-- Prove2me | Theorems.hex_4b.hex_e9.Thm_Formalism_MainNotions_DIV_chain_divisor_recursion_levels
-- name    : Formalism.MainNotions.DIV.chain_divisor_recursion_levels
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:58.593699+00:00
-- url     : https://prove2.me/theorems/4be961e0-7795-5087-a7fd-35fe47166ba7
-- title:
--   DIV: chain divisor recursion levels
-- statement:
--   The DIV construction uses the chain divisor recursion levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L908-L917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L908-L917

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

theorem Formalism.MainNotions.DIV.chain_divisor_recursion_levels (D : D7) (L : SizeData₂ D) (Z : DivX D) (X20 : Formalism.MainNotions.InnerProductFormulaField.Loc D) {Am : AmbForm D (RowSide.sharp D)}
    (X36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc D Am)
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (Cl C Ch Ch' : ℝ) (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Stmt D L Z X36 K C Ch Ch')
    (hAR : ArchimedeanTheoremFiveParts X36.ar) (pA : Formalism.MainNotions.InnerProductFormulaField.ConjugationNormInvariance D Z X20) (pN : Formalism.MainNotions.InnerProductFormulaField.IsotypicPartsNonzero D) (p3 : Formalism.MainNotions.InnerProductFormulaField.PointsLemma D Z)
    (p6 : Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound D L Cl) (hk : DV.KapRBase Z)
    (hsz : Cl * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La ≤ L.sc.b)
    (hG : Formalism.MainNotions.AbsolutelyIrreducibleSpan.HypGap D X36) (locJunk_chart : SquareLeaves D L Z X36 K) : Formalism.MainNotions.AbsolutelyIrreducibleSpan.aux₃ D L X36 C Ch Ch' := by sorry
