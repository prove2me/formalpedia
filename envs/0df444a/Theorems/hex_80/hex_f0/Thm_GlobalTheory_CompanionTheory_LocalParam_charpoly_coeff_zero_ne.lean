-- Prove2me | Theorems.hex_80.hex_f0.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_coeff_zero_ne
-- name    : GlobalTheory.CompanionTheory.LocalParam.charpoly_coeff_zero_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:17.709133+00:00
-- url     : https://prove2.me/theorems/80f0ce55-d208-51ce-ae16-689be48abd97
-- title:
--   Local Param: charpoly coeff zero ne
-- statement:
--   The Local Param construction uses the charpoly coeff zero ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L67-L74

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

theorem GlobalTheory.CompanionTheory.LocalParam.charpoly_coeff_zero_ne {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Module.End ℂ V) (hB : IsUnit B) : B.charpoly.coeff 0 ≠ 0 := by sorry
