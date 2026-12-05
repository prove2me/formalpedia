-- Prove2me | Theorems.hex_89.hex_f2.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow
-- name    : GlobalTheory.CompanionTheory.LocalParam.charpoly_eq_of_trace_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:30.82848+00:00
-- url     : https://prove2.me/theorems/89f2f4f8-8969-55f3-894c-e396758ee348
-- title:
--   Local Param: charpoly eq of trace pow
-- statement:
--   The Local Param construction uses the charpoly eq of trace pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L81-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L81-L99

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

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

theorem GlobalTheory.CompanionTheory.LocalParam.charpoly_eq_of_trace_pow {n : ℕ} (M M' : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ j : ℕ, 0 < j → (M ^ j).trace = (M' ^ j).trace) : M.charpoly = M'.charpoly := by sorry
