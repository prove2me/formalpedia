-- Prove2me | Theorems.hex_b6.hex_5a.Thm_GlobalTheory_HodgeConjLength_mk_mem_torsion
-- name    : GlobalTheory.HodgeConjLength.mk_mem_torsion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:18.388286+00:00
-- url     : https://prove2.me/theorems/b65af060-c652-4fb4-865d-25da71822c25
-- title:
--   Hodge Conj Length: mk mem torsion
-- statement:
--   The Hodge Conj Length construction uses the mk mem torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L68-L77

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

theorem GlobalTheory.HodgeConjLength.mk_mem_torsion [IsDomain R] (P : Submodule R A) (x : A) :
    (Submodule.Quotient.mk x : A ⧸ P) ∈ torsion R (A ⧸ P) ↔ ∃ r : R, r ≠ 0 ∧ r • x ∈ P := by sorry
