-- Prove2me | Theorems.hex_b8.hex_32.Thm_GlobalTheory_UPel_HT_LieLin_mem_eigSub
-- name    : GlobalTheory.UPel.HT.LieLin.mem_eigSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:53.096196+00:00
-- url     : https://prove2.me/theorems/b832b9de-b47f-56d6-8c03-1023b1bc07e8
-- title:
--   Lie Lin: mem eig Sub
-- statement:
--   The Lie Lin construction uses the mem eig Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatActApply.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatActApply.lean#L20-L21

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open NumberField
variable {O T V : Type} [CommRing O] [CommRing T] [AddCommGroup V] [Module T V]

theorem GlobalTheory.UPel.HT.LieLin.mem_eigSub {μ : O →+* Module.End T V} {τ : O →+* T} {v : V} :
    v ∈ eigSub μ τ ↔ ∀ c, μ c v = τ c • v := by sorry
