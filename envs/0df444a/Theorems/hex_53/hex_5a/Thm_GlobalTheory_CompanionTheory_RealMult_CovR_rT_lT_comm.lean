-- Prove2me | Theorems.hex_53.hex_5a.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_lT_comm
-- name    : GlobalTheory.CompanionTheory.RealMult.CovR.rT_lT_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:49.725332+00:00
-- url     : https://prove2.me/theorems/535afa65-8ac9-41d0-a0ac-f8b82807971c
-- title:
--   Cov R: r T l T comm
-- statement:
--   The Cov R construction uses the r T l T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverByAcyclicPair.lean#L395-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverByAcyclicPair.lean#L395-L400

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

theorem GlobalTheory.CompanionTheory.RealMult.CovR.rT_lT_comm (S T : Module.End ℂ Z) :
    Commute (S.rTensor Z : Module.End ℂ (Z ⊗[ℂ] Z)) (T.lTensor Z) := by sorry
