-- Prove2me | Theorems.hex_bd.hex_8b.Thm_Formalism_MainNotions_DIV_division_chain_square_statement
-- name    : Formalism.MainNotions.DIV.division_chain_square_statement
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:19:48.475628+00:00
-- url     : https://prove2.me/theorems/bd8bdb56-0188-57e5-ac09-b8127aa8061d
-- title:
--   DIV: division chain square statement
-- statement:
--   The DIV construction uses the division chain square statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1081-L1093
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1081-L1093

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

theorem Formalism.MainNotions.DIV.division_chain_square_statement (A : ProvA) (XF20 : Formalism.MainNotions.InnerProductFormulaField.LocF Fm)
    {AF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), AmbForm (Fm.D x i) (RowSide.sharp (Fm.D x i))}
    (XF36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc (Fm.D x i) (AF x hx i))
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (Cl C Ch Ch' : ℝ) (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.ErrorExponentStatement K C Ch Ch' Fm XF36)
    (hAR : ArchimedeanTheoremFiveParts A) (p20 : Formalism.MainNotions.InnerProductFormulaField.OrbitValuationBound Fm XF20)
    (p6 : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound (Fm.D x i) (Fm.L x i) Cl)
    (hsz : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x,
      Cl * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.N (Fm.D x i).R.m : ℝ) ^ 2 * (Fm.L x i).La ≤ (Fm.L x i).sc.b)
    (hA36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), (XF36 x hx i).ar = A)
    (locJunk_chart : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SquareLeaves (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF36 x hx i) K) :
    Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion1Family Fm XF36 ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion2Family Fm XF36 C ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion3Family Fm XF36 Ch Ch' := by sorry
