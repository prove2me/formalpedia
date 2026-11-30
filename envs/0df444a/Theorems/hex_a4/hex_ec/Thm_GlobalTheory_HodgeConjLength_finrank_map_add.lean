-- Prove2me | Theorems.hex_a4.hex_ec.Thm_GlobalTheory_HodgeConjLength_finrank_map_add
-- name    : GlobalTheory.HodgeConjLength.finrank_map_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:37.786735+00:00
-- url     : https://prove2.me/theorems/a4ec2d75-a74a-4328-aa65-d5206111cf99
-- title:
--   Hodge Conj Length: finrank map add
-- statement:
--   The Hodge Conj Length construction uses the finrank map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L141-L146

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

theorem GlobalTheory.HodgeConjLength.finrank_map_add (f : A →ₗ[R] B) (P : Submodule R A) :
    finrank R (P.map f) + finrank R (P ⊓ LinearMap.ker f : Submodule R A) = finrank R P := by sorry
