-- Prove2me | Theorems.hex_d6.hex_83.Thm_GlobalTheory_Shin_HcAssoc_card_right
-- name    : GlobalTheory.Shin.HcAssoc.card_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:39:00.186+00:00
-- url     : https://prove2.me/theorems/d683f7c0-f09a-4fa6-9fba-17e27f0326d4
-- title:
--   Hc Assoc: card right
-- statement:
--   The Hc Assoc construction uses the card right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L287-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L287-L313

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.card_right [Finite F] {a b c n : ℕ} (hn : n = a + b + c) :
    Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)} * Nat.card (GL (Fin (b + c)) F) =
      Nat.card {p : GL (Fin (b + c)) F // InPar b p} * Nat.card {p : GL (Fin n) F // InPar a p} := by sorry
