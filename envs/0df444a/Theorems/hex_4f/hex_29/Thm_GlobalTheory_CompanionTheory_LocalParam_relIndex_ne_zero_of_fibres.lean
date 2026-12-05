-- Prove2me | Theorems.hex_4f.hex_29.Thm_GlobalTheory_CompanionTheory_LocalParam_relIndex_ne_zero_of_fibres
-- name    : GlobalTheory.CompanionTheory.LocalParam.relIndex_ne_zero_of_fibres
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:21:01.431828+00:00
-- url     : https://prove2.me/theorems/4f294a04-f958-535d-9ef7-aeca33dc9a98
-- title:
--   Local Param: rel Index ne zero of fibres
-- statement:
--   The Local Param construction uses the rel Index ne zero of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L132-L146

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.LocalParam.relIndex_ne_zero_of_fibres {G S : Type*} [Group G] {H U : Subgroup G} (f : G → S)
    (hf : (f '' (U : Set G)).Finite)
    (hfib : ∀ u ∈ U, ∀ v ∈ U, f u = f v → u⁻¹ * v ∈ H) : H.relIndex U ≠ 0 := by sorry
