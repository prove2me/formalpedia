-- Prove2me | Theorems.hex_ae.hex_c2.Thm_Formalism_MainNotions_DIV_HypG_of_WtHyp
-- name    : Formalism.MainNotions.DIV.HypG_of_WtHyp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:23.177334+00:00
-- url     : https://prove2.me/theorems/aec2ae48-4e8a-5adf-adb9-8c4a90920d1e
-- title:
--   DIV: Hyp G of Wt Hyp
-- statement:
--   The DIV construction uses the Hyp G of Wt Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L113-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L113-L151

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
open Formalism.BasicNotions MeasureTheory Matrix ComplexConjugate

theorem Formalism.MainNotions.DIV.HypG_of_WtHyp {D : D7} (T : ThetaX D) (hW : Formalism.MainNotions.ZetaProductPairs.WtHyp T) (j : ℕ) (hj : j + 1 ≤ D.R.m)
    (τ : D.what₂.Tau) (al be ga de : List ℚ) (c c' : ℚ)
    (h1 : ∀ a, (TH.lamA al be ga de a + c, a.isLeft) ∈ (Formalism.MainNotions.ZetaProductPairs.parD T).Dpar j τ)
    (h2 : ∀ a, (TH.lamA' D.R.t al be ga de a + c', a.isLeft) ∈ (Formalism.MainNotions.ZetaProductPairs.parD T).Dpar (j + 1) τ)
    (hp : al.length + be.length = (sigYD D.R j).1) (hq : ga.length + de.length = (sigYD D.R j).2)
    (hn : al.length + be.length + ga.length + de.length = D.R.rankY j) :
    TH.HypG D.R.t al be ga de := by sorry
