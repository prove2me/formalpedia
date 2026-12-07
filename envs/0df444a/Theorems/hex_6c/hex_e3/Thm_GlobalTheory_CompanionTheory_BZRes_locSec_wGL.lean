-- Prove2me | Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_BZRes_locSec_wGL
-- name    : GlobalTheory.CompanionTheory.BZRes.locSec_wGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:15.065679+00:00
-- url     : https://prove2.me/theorems/6ce37466-4a00-5455-8956-1d0f4ad8417f
-- title:
--   BZRes: loc Sec w GL
-- statement:
--   The BZRes construction uses the loc Sec w GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionOpenCell.lean#L57-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionOpenCell.lean#L57-L100

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_63.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCell
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZRes.locSec_wGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ}
    (h : (i + 1) + t = i + t + 1) : LocSec (parab k (two (stdSum h))) (Mir k (i + t)) (wGL k h) := by sorry
