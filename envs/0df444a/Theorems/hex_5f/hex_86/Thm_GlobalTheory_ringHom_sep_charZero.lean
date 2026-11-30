-- Prove2me | Theorems.hex_5f.hex_86.Thm_GlobalTheory_ringHom_sep_charZero
-- name    : GlobalTheory.ringHom_sep_charZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:36:54.14106+00:00
-- url     : https://prove2.me/theorems/5f866472-3466-5a59-a3e1-a35edac20477
-- title:
--   Global Theory: ring Hom sep char Zero
-- statement:
--   The Global Theory construction uses the ring Hom sep char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L6-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L6-L38

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.ringHom_sep_charZero (k : Type) [Field k] [CharZero k] (C : Type) [CommRing C]
    (S : Finset (C →+* k)) (χ₀ : C →+* k) : ∃ c : C, ∀ χ ∈ S, χ ≠ χ₀ → χ c ≠ χ₀ c := by sorry
