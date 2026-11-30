-- Prove2me | Theorems.hex_c8.hex_a4.Thm_GlobalTheory_WedgeAnticomm_sgn_erase_of_mem
-- name    : GlobalTheory.WedgeAnticomm.sgn_erase_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:50.061687+00:00
-- url     : https://prove2.me/theorems/c8a4c888-daeb-478e-b491-6dfc13fdce9f
-- title:
--   Wedge Anticomm: sgn erase of mem
-- statement:
--   The Wedge Anticomm construction uses the sgn erase of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeAnticomm.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeAnticomm.lean#L8-L19

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.WedgeAnticomm

theorem GlobalTheory.WedgeAnticomm.sgn_erase_of_mem {m : ℕ} {i : Fin m} (k : Fin m) {S : Finset (Fin m)} (hi : i ∈ S) :
    sgn k (S.erase i) = sgn k S * (if i < k then -1 else 1) := by sorry
