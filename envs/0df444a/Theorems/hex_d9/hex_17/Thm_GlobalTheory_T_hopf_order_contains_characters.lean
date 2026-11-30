-- Prove2me | Theorems.hex_d9.hex_17.Thm_GlobalTheory_T_hopf_order_contains_characters
-- name    : GlobalTheory.T.hopf_order_contains_characters
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:27:41.414796+00:00
-- url     : https://prove2.me/theorems/d917de69-2455-4363-b0ce-9f76d22d01fb
-- title:
--   T: hopf order contains characters
-- statement:
--   The T construction uses the hopf order contains characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharactersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharactersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_9c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_contains_characters : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] [IsIntegrallyClosed R] (A : Subalgebra R (T → R)), IsHopfOrder A → ∀ χ : T →* Rˣ, (fun t => ((χ t : Rˣ) : R)) ∈ A := by sorry
