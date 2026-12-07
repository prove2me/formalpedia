-- Prove2me | Theorems.hex_65.hex_df.Thm_GlobalTheory_CompanionTheory_BZRes_locSec_parab_mir_one
-- name    : GlobalTheory.CompanionTheory.BZRes.locSec_parab_mir_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:06.481084+00:00
-- url     : https://prove2.me/theorems/65df613d-1272-5fbf-860a-f723679b9bad
-- title:
--   BZRes: loc Sec parab mir one
-- statement:
--   The BZRes construction uses the loc Sec parab mir one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionClosedCell.lean#L11-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionClosedCell.lean#L11-L89

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_4b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCell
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes

theorem GlobalTheory.CompanionTheory.BZRes.locSec_parab_mir_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {i t : ℕ} (h : (i + 1) + t = i + t + 1) (ht : 0 < t) :
    LocSec (parab k (two (stdSum h))) (Mir k (i + t)) 1 := by sorry
