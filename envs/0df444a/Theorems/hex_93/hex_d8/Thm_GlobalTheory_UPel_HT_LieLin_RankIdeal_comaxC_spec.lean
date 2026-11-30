-- Prove2me | Theorems.hex_93.hex_d8.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_comaxC_spec
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.comaxC_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:29.244764+00:00
-- url     : https://prove2.me/theorems/93d8eaec-9afa-5604-b36f-f6954237f195
-- title:
--   Rank Ideal: comax C spec
-- statement:
--   The Rank Ideal construction uses the comax C spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTwoMulRhoSubTr.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTwoMulRhoSubTr.lean#L44-L50

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open NumberField
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.comaxC_spec (b : Base D R) {i j : Fin D.a} (h : i ≠ j) :
    ((comaxC b i j).sum fun x r => r * (b.t i x - b.t j x)) = 1 := by sorry
