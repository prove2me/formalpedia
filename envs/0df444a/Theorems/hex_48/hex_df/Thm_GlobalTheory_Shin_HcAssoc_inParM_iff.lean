-- Prove2me | Theorems.hex_48.hex_df.Thm_GlobalTheory_Shin_HcAssoc_inParM_iff
-- name    : GlobalTheory.Shin.HcAssoc.inParM_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:57.087673+00:00
-- url     : https://prove2.me/theorems/48df016d-8ce2-4564-9be0-0ac6c350f737
-- title:
--   Hc Assoc: in Par M iff
-- statement:
--   The Hc Assoc construction uses the in Par M iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L158-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L158-L169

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

theorem GlobalTheory.Shin.HcAssoc.inParM_iff {a n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    InParM a M ↔ ∀ i j : ℕ, i < n → j < a → a ≤ i → ent M i j = 0 := by sorry
