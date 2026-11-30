-- Prove2me | Theorems.hex_d7.hex_4f.Thm_GlobalTheory_HodgeConjLength_length_le_add
-- name    : GlobalTheory.HodgeConjLength.length_le_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:43.836488+00:00
-- url     : https://prove2.me/theorems/d74f72ac-d4d2-42f7-902e-a00be4308ebe
-- title:
--   Hodge Conj Length: length le add
-- statement:
--   The Hodge Conj Length construction uses the length le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L11-L21

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

theorem GlobalTheory.HodgeConjLength.length_le_add (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : LinearMap.ker g ≤ LinearMap.range f) :
    Module.length R B ≤ Module.length R A + Module.length R C := by sorry
