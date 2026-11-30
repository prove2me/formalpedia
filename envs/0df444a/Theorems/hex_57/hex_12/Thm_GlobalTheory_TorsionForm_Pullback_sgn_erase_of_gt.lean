-- Prove2me | Theorems.hex_57.hex_12.Thm_GlobalTheory_TorsionForm_Pullback_sgn_erase_of_gt
-- name    : GlobalTheory.TorsionForm.Pullback.sgn_erase_of_gt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:02.12409+00:00
-- url     : https://prove2.me/theorems/571297fe-f254-4989-ac30-c63364e76418
-- title:
--   Pullback: sgn erase of gt
-- statement:
--   The Pullback construction uses the sgn erase of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L18-L25

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback

theorem GlobalTheory.TorsionForm.Pullback.sgn_erase_of_gt {m : ℕ} {i k : Fin m} (hik : i < k) {S : Finset (Fin m)} (hi : i ∈ S) :
    sgn k (S.erase i) = -sgn k S := by sorry
