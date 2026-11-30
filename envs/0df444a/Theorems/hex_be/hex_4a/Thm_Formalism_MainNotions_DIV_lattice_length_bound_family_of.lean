-- Prove2me | Theorems.hex_be.hex_4a.Thm_Formalism_MainNotions_DIV_lattice_length_bound_family_of
-- name    : Formalism.MainNotions.DIV.lattice_length_bound_family_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:12.782232+00:00
-- url     : https://prove2.me/theorems/be4a6f33-b82c-52cf-9448-ecd3812d7ca8
-- title:
--   DIV: lattice length bound family of
-- statement:
--   The DIV construction uses the lattice length bound family of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L989-L995
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L989-L995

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

theorem Formalism.MainNotions.DIV.lattice_length_bound_family_of (A : ProvA) (XF : Formalism.MainNotions.InnerProductFormulaField.LocF Fm) (C K CH : ℝ)
    (S : Formalism.MainNotions.InnerProductFormulaField.SizesFamily C K Fm A XF) (hH : Formalism.MainNotions.InnerProductFormulaField.HypF Fm) (hA : Formalism.MainNotions.InnerProductFormulaField.AdmF Fm A XF) (hC : 0 ≤ C)
    (hS : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.admS (Fm.D x i) (XF x hx i) (Fm.L x i) C)
    (hLp : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, 0 ≤ Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ∧
      Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ≤ K * (Fm.L x i).La) :
    ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound (Fm.D x i) (Fm.L x i) (3 * C * K) := by sorry
