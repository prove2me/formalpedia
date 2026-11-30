-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_HodgeConjLength_finrank_eq_of_smul_mem
-- name    : GlobalTheory.HodgeConjLength.finrank_eq_of_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:40.007004+00:00
-- url     : https://prove2.me/theorems/68f01cbc-05af-4509-9d8e-86b20e4c9acc
-- title:
--   Hodge Conj Length: finrank eq of smul mem
-- statement:
--   The Hodge Conj Length construction uses the finrank eq of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L165-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L165-L173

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
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R A]

theorem GlobalTheory.HodgeConjLength.finrank_eq_of_smul_mem (P : Submodule R A) (h : ∀ x, ∃ r : R, r ≠ 0 ∧ r • x ∈ P) :
    finrank R P = finrank R A := by sorry
