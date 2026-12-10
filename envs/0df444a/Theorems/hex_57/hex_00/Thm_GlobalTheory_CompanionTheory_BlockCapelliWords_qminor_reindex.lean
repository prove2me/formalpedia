-- Prove2me | Theorems.hex_57.hex_00.Thm_GlobalTheory_CompanionTheory_BlockCapelliWords_qminor_reindex
-- name    : GlobalTheory.CompanionTheory.BlockCapelliWords.qminor_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:17:59.582163+00:00
-- url     : https://prove2.me/theorems/57000c06-eee1-5078-aee5-c74c933b9b30
-- title:
--   Block Capelli Words: qminor reindex
-- statement:
--   The Block Capelli Words construction uses the qminor reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantReductionReal.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantReductionReal.lean#L20-L26

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Definitions.hex_1c.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantReductionReal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_center_UD_le
import Theorems.hex_68.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_central_letters
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_evB_intertwine
import Theorems.hex_cb.hex_0d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_comm
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_single
import Theorems.hex_eb.hex_50.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_levRel_xl
import Theorems.hex_9e.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eb
import Theorems.hex_45.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_qdet_map
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xl_apply
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xs_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.REAL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.PairMult.CenScal (UD Ds eb mi eu xl xl_apply xs_same levRel_xl leftMulLetter negRightMulLetterShift central_letters evB_intertwine
  mem_of_eb center_UD_le glHom glHom_comm glHom_single qdet_map)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockCapelliWords
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.BlockCapelliWords.qminor_reindex {A : Type} [Ring A] [Algebra ℂ A] {t : ℕ} (X : Fin n → Fin n → A) (f : Fin t → Fin n)
    (hf : Function.Injective f) (u : ℂ) : qminor X f f u = qdet (fun i k => X (f i) (f k)) u := by sorry
