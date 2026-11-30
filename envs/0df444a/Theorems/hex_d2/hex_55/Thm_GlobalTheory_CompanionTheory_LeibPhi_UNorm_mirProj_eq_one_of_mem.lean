-- Prove2me | Theorems.hex_d2.hex_55.Thm_GlobalTheory_CompanionTheory_LeibPhi_UNorm_mirProj_eq_one_of_mem
-- name    : GlobalTheory.CompanionTheory.LeibPhi.UNorm.mirProj_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:40:29.621556+00:00
-- url     : https://prove2.me/theorems/d255d0db-2fc7-5ad9-bd74-7c26ef175c34
-- title:
--   UNorm: mir Proj eq one of mem
-- statement:
--   The UNorm construction uses the mir Proj eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentNormal.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentNormal.lean#L10-L21

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_b8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.UNorm

theorem GlobalTheory.CompanionTheory.LeibPhi.UNorm.mirProj_eq_one_of_mem {k : Type} [Field k] {n : ℕ} (u : Mir k n) (hu : u ∈ MirUin k n) :
    mirabolicProjection k n u = 1 := by sorry
