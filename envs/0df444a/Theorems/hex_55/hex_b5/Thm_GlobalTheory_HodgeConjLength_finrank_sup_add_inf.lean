-- Prove2me | Theorems.hex_55.hex_b5.Thm_GlobalTheory_HodgeConjLength_finrank_sup_add_inf
-- name    : GlobalTheory.HodgeConjLength.finrank_sup_add_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:38.85095+00:00
-- url     : https://prove2.me/theorems/55b5430e-2f7d-423f-a35c-9689548167d8
-- title:
--   Hodge Conj Length: finrank sup add inf
-- statement:
--   The Hodge Conj Length construction uses the finrank sup add inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L148-L153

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

theorem GlobalTheory.HodgeConjLength.finrank_sup_add_inf (P Q : Submodule R A) :
    finrank R (P ⊔ Q : Submodule R A) + finrank R (P ⊓ Q : Submodule R A) =
      finrank R P + finrank R Q := by sorry
