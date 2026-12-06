-- Prove2me | Theorems.hex_58.hex_51.Thm_GlobalTheory_T_multiplicity_linearCharacter_eq_characterSum
-- name    : GlobalTheory.T.multiplicity_linearCharacter_eq_characterSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:39:03.596413+00:00
-- url     : https://prove2.me/theorems/5851638b-d80f-5a5f-b23d-75236a31150b
-- title:
--   T: multiplicity linear Character eq character Sum
-- statement:
--   The T construction uses the multiplicity linear Character eq character Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityLinearCharacterEqCharacterSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityLinearCharacterEqCharacterSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_24.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSum
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multiplicity_linearCharacter_eq_characterSum : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] (τ : Representation K G W) (H : Subgroup G) [Fintype H] (ψ : H →* Kˣ), (Formalism.IndefR.IndefiniteEpsilonOperator.nOf τ ⟨H, ψ⟩ : K) = (Nat.card H : K)⁻¹ * ∑ h : H, Formalism.IndefR.TransferLatticeStatement.charOf τ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) := by sorry
