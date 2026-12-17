-- Prove2me | Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PairIsoK_exists_coeff
-- name    : GlobalTheory.CompanionTheory.Ar.PairIsoK.exists_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:39:05.982476+00:00
-- url     : https://prove2.me/theorems/95d0c36a-22fe-50f2-8263-0ed515317a24
-- title:
--   Pair Iso K: exists coeff
-- statement:
--   The Pair Iso K construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/PairIso.lean#L123-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/PairIso.lean#L123-L153

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPointStatement
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptMultihomogFormStatement
import Definitions.hex_5a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompareStatement
import Definitions.hex_5d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptFlagStatement
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_78.hex_ad.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HodgeCompactPullback
import Definitions.hex_60.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtensionStatement
import Definitions.hex_60.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeHostAutPermutationStatement
import Definitions.hex_e1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompareStatement
import Definitions.hex_02.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JNormal
import Definitions.hex_28.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflag
import Definitions.hex_12.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TIdeal
import Definitions.hex_df.hex_7d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_PairIso
import Theorems.hex_ce.hex_90.Thm_GlobalTheory_ExpansionValueZero_exists_coeff
import Theorems.hex_bb.hex_41.Thm_GlobalTheory_LevelExpansion_exists_coeff
import Theorems.hex_35.hex_f5.Thm_GlobalTheory_PushInv_exists_coeff
import Theorems.hex_c2.hex_d6.Thm_GlobalTheory_RaisedAmple_exists_coeff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PairIsoK

theorem GlobalTheory.CompanionTheory.Ar.PairIsoK.exists_coeff {Ωa Ω' E₁ E' : Type} [Field Ωa] [Field Ω'] [Algebra Ωa Ω'] [AddCommGroup E₁] [Module Ωa E₁]
    [AddCommGroup E'] [Module Ω' E'] {j : E₁ →+ E'} {S : Type} {r : S → ℕ} {V : S → Submodule Ωa E₁}
    {b : ∀ s, Fin (r s) → E'} {d : ℕ} (h : IsGenericFlag (Ω' := Ω') j V b d) (s : S) {n : ℕ} (c : Fin n → E₁)
    (hc : Submodule.span Ωa (Set.range c) = V s) :
    ∃ m : Matrix (Fin n) (Fin (r s)) Ω', ∀ k, b s k = ∑ l, m l k • j (c l) := by sorry
