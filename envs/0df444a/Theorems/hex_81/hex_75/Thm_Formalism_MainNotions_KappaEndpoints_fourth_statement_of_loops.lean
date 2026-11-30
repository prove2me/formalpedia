-- Prove2me | Theorems.hex_81.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_fourth_statement_of_loops
-- name    : Formalism.MainNotions.KappaEndpoints.fourth_statement_of_loops
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:23:03.352693+00:00
-- url     : https://prove2.me/theorems/81756a5e-1646-559f-bd11-761ba3fb8ca0
-- title:
--   Kappa Endpoints: fourth statement of loops
-- statement:
--   The Kappa Endpoints construction uses the fourth statement of loops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L1444-L1498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L1444-L1498

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.KappaEndpoints.fourth_statement_of_loops (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Aa C CX c A : ℝ)
    (hS5 : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ u, Cnt.Hyp D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa)
    (h1 : ∀ u, UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa C)
    (hX : ∀ u, UnitaryVolumeMass.stX D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa CX c)
    (hC : 0 ≤ C) (hCA : 3 * C ≤ A) (hCX : 0 ≤ CX) (hCXA : CX ≤ A) (hc0 : 0 ≤ c) (hc : c ≤ D.R.k * D.host.v) (hkv : 0 < (D.R.k : ℝ) * D.host.v)
    (hbig : C * D.R.k * large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 2) ≤ A ^ (D.R.k - 1))
    (hM : ∀ u, chk_MassSum D u)
    (hone : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ u, chk_SCone D large₂ u A) :
    LatticeIndexAndWeightTheory.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 A := by sorry
