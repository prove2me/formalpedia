-- Prove2me | Theorems.hex_bc.hex_5e.Thm_GlobalTheory_multiplicity_linearCharacter_eq_characterSum_nOf_eq_charSum
-- name    : GlobalTheory.multiplicity_linearCharacter_eq_characterSum.nOf_eq_charSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:39.719196+00:00
-- url     : https://prove2.me/theorems/bc5e4366-072e-5553-aa3f-f4825e071881
-- title:
--   multiplicity linear Character eq character Sum: n Of eq char Sum
-- statement:
--   The multiplicity linear Character eq character Sum construction uses the n Of eq char Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityLinearCharacterEqCharacterSum.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicityLinearCharacterEqCharacterSum.lean#L11-L39

import Mathlib
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_24.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV NumberField Module
noncomputable section
open GlobalTheory GlobalTheory.multiplicity_linearCharacter_eq_characterSum

theorem GlobalTheory.multiplicity_linearCharacter_eq_characterSum.nOf_eq_charSum : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] (τ : Representation K G W) (H : Subgroup G) [Fintype H] (ψ : H →* Kˣ), (Formalism.IndefR.IndefiniteEpsilonOperator.nOf τ ⟨H, ψ⟩ : K) = (Nat.card H : K)⁻¹ * ∑ h : H, Formalism.IndefR.TransferLatticeStatement.charOf τ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) := by sorry
