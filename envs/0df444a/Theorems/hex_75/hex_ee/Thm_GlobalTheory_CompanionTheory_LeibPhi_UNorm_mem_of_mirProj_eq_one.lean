-- Prove2me | Theorems.hex_75.hex_ee.Thm_GlobalTheory_CompanionTheory_LeibPhi_UNorm_mem_of_mirProj_eq_one
-- name    : GlobalTheory.CompanionTheory.LeibPhi.UNorm.mem_of_mirProj_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:40:28.95486+00:00
-- url     : https://prove2.me/theorems/75ee5c25-4a13-54ca-a323-ed8938c49a09
-- title:
--   UNorm: mem of mir Proj eq one
-- statement:
--   The UNorm construction uses the mem of mir Proj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentNormal.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentNormal.lean#L23-L54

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

theorem GlobalTheory.CompanionTheory.LeibPhi.UNorm.mem_of_mirProj_eq_one {k : Type} [Field k] {n : ℕ} (u : Mir k n) (hu : mirabolicProjection k n u = 1) :
    u ∈ MirUin k n := by sorry
