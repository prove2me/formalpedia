-- Prove2me | Theorems.hex_bd.hex_09.Thm_GlobalTheory_T_surjective_of_noetherian_case
-- name    : GlobalTheory.T.surjective_of_noetherian_case
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:06:07.012699+00:00
-- url     : https://prove2.me/theorems/bd097f5f-1634-59e7-8969-b1c4d74bb546
-- title:
--   T: surjective of noetherian case
-- statement:
--   The T construction uses the surjective of noetherian case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfNoetherianCase.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfNoetherianCase.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCountCompactFinite
import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfNoetherianCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.surjective_of_noetherian_case : ∀ (q : ℕ) [NeZero q], (∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) → ∀ i : ℤ, Function.Surjective (gmPhi q A i)) → ∀ (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ i : ℤ, Function.Surjective (gmPhi q A i) := by sorry
