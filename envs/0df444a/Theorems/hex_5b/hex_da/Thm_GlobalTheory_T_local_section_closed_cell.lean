-- Prove2me | Theorems.hex_5b.hex_da.Thm_GlobalTheory_T_local_section_closed_cell
-- name    : GlobalTheory.T.local_section_closed_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:09.955294+00:00
-- url     : https://prove2.me/theorems/5bda13a9-bc54-5cb2-9589-289b6c91788b
-- title:
--   T: local section closed cell
-- statement:
--   The T construction uses the local section closed cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionClosedCellStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionClosedCellStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCell
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_d1.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCellStatement
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_section_closed_cell : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ} (h : (i + 1) + t = i + t + 1), 0 < t → LocSec (parab k (two (stdSum h))) (Mir k (i + t)) 1 := by sorry
