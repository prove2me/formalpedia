-- Prove2me | Theorems.hex_c8.hex_13.Thm_GlobalTheory_PMon_Ram_card_le_index_mul_card_map_inf
-- name    : GlobalTheory.PMon.Ram.card_le_index_mul_card_map_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:23.645941+00:00
-- url     : https://prove2.me/theorems/c813657f-eae4-534f-a239-fd44590bb7ce
-- title:
--   Ram: card le index mul card map inf
-- statement:
--   The Ram construction uses the card le index mul card map inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeIndexMulCardMapInf.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeIndexMulCardMapInf.lean#L6-L22

import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeIndexMulCardMapInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.card_le_index_mul_card_map_inf (G H : Type) [Group G] [Group H] [Finite H]
    (f : G →* H) (N : Subgroup G) (I : Subgroup H) (hf : Function.Surjective f)
    (hN : N.index ≠ 0) : Nat.card ↥I ≤ N.index * Nat.card ↥(N.map f ⊓ I) := by sorry
