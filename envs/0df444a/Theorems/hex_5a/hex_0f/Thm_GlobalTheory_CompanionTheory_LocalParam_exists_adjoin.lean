-- Prove2me | Theorems.hex_5a.hex_0f.Thm_GlobalTheory_CompanionTheory_LocalParam_exists_adjoin
-- name    : GlobalTheory.CompanionTheory.LocalParam.exists_adjoin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:29.039466+00:00
-- url     : https://prove2.me/theorems/5a0f90d3-9148-5de6-8db9-0394314d5ccf
-- title:
--   Local Param: exists adjoin
-- statement:
--   The Local Param construction uses the exists adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L111-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L111-L130

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam

theorem GlobalTheory.CompanionTheory.LocalParam.exists_adjoin {G : Type*} [Group G] (K : Subgroup G) (g : G)
    (hK : ∀ m : ℤ, ∀ k ∈ K, g ^ m * k * g ^ (-m) ∈ K) :
    ∃ H : Subgroup G, K ≤ H ∧ g ∈ H ∧ ∀ u ∈ H, ∃ m : ℤ, u * g ^ m ∈ K := by sorry
