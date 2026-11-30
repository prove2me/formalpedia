-- Prove2me | Theorems.hex_b6.hex_b7.Thm_GlobalTheory_Shin_HcGal_isUnit_map_iff
-- name    : GlobalTheory.Shin.HcGal.isUnit_map_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:11.211626+00:00
-- url     : https://prove2.me/theorems/b6b7de66-69c7-4a80-bc69-bbc98c598658
-- title:
--   Hc Gal: is Unit map iff
-- statement:
--   The Hc Gal construction uses the is Unit map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLFieldAutomorphism.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLFieldAutomorphism.lean#L23-L28

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcGal
variable {F F' : Type} [Field F] [Field F']

theorem GlobalTheory.Shin.HcGal.isUnit_map_iff (t : F →+* F') {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsUnit (M.map t) ↔ IsUnit M := by sorry
