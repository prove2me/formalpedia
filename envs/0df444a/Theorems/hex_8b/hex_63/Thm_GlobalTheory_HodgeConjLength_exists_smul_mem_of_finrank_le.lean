-- Prove2me | Theorems.hex_8b.hex_63.Thm_GlobalTheory_HodgeConjLength_exists_smul_mem_of_finrank_le
-- name    : GlobalTheory.HodgeConjLength.exists_smul_mem_of_finrank_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:43.907798+00:00
-- url     : https://prove2.me/theorems/8b635f98-24fb-42d4-bc40-0985530c4d7e
-- title:
--   Hodge Conj Length: exists smul mem of finrank le
-- statement:
--   The Hodge Conj Length construction uses the exists smul mem of finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L155-L163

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

theorem GlobalTheory.HodgeConjLength.exists_smul_mem_of_finrank_le {P Q : Submodule R A} (h : P ≤ Q)
    (hr : finrank R Q ≤ finrank R P) (x : A) (hx : x ∈ Q) : ∃ r : R, r ≠ 0 ∧ r • x ∈ P := by sorry
