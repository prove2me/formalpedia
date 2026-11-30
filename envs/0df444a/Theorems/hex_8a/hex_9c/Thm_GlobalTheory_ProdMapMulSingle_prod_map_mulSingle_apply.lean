-- Prove2me | Theorems.hex_8a.hex_9c.Thm_GlobalTheory_ProdMapMulSingle_prod_map_mulSingle_apply
-- name    : GlobalTheory.ProdMapMulSingle.prod_map_mulSingle_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:21.880826+00:00
-- url     : https://prove2.me/theorems/8a9cb882-7fd4-4e8d-b76d-b9e49e90cd95
-- title:
--   Prod Map Mul Single: prod map mul Single apply
-- statement:
--   The Prod Map Mul Single construction uses the prod map mul Single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdMapMulSingleApply.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdMapMulSingleApply.lean#L7-L20

import Mathlib
import Definitions.hex_6e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdMapMulSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.ProdMapMulSingle

theorem GlobalTheory.ProdMapMulSingle.prod_map_mulSingle_apply {ι : Type u_1} [DecidableEq ι] {M : ι → Type u_2}
    [(i : ι) → Monoid (M i)] (x : (i : ι) → M i) (l : List ι) (hl : List.Nodup l) (w : ι) :
    List.prod (List.map (fun (i : ι) ↦ Pi.mulSingle i (x i)) l) w
      = if w ∈ l then x w else (1 : M w) := by sorry
