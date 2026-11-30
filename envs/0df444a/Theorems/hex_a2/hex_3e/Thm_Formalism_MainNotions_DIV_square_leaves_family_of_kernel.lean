-- Prove2me | Theorems.hex_a2.hex_3e.Thm_Formalism_MainNotions_DIV_square_leaves_family_of_kernel
-- name    : Formalism.MainNotions.DIV.square_leaves_family_of_kernel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:53:55.110682+00:00
-- url     : https://prove2.me/theorems/a23e957f-0ceb-5849-be6a-9333f445983d
-- title:
--   DIV: square leaves family of kernel
-- statement:
--   The DIV construction uses the square leaves family of kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1267-L1279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L1267-L1279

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

theorem Formalism.MainNotions.DIV.square_leaves_family_of_kernel {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    {VF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.Lev (Fm.D x i)}
    {AF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AmbForm (Fm.D x i) (VF x hx i).S}
    (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.LocV (Fm.D x i) (VF x hx i) (AF x hx i))
    (LF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.KudlaSiegelWeil.Loc (Fm.D x i) (Fm.ex x hx i).th)
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (S35 : Formalism.MainNotions.KudlaSiegelWeil.KudlaFamilyStatement Fm LF) (P35p : Formalism.MainNotions.KudlaSiegelWeil.PinF Fm LF) (locJunk_be_pd : Formalism.MainNotions.KudlaSiegelWeil.AdmF Fm LF)
    (tie : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TieCsq (Fm.ex x hx i).th (LF x hx i) (XF x hx i))
    (sq : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), CommutationSquares (Fm.ex x hx i).th (LF x hx i) (XF x hx i))
    (L0 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SquareLeavesWithoutCommutation (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF x hx i) K) :
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SquareLeaves (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF x hx i) K := by sorry
