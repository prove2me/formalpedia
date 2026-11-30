-- Prove2me | Theorems.hex_aa.hex_7f.Thm_GlobalTheory_T_hecke_comm_of_irreducible_multiplicity_le_one
-- name    : GlobalTheory.T.hecke_comm_of_irreducible_multiplicity_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:38:16.962134+00:00
-- url     : https://prove2.me/theorems/aa7f0b8d-f174-5044-8e6c-dfaabd2b1471
-- title:
--   T: hecke comm of irreducible multiplicity le one
-- statement:
--   The T construction uses the hecke comm of irreducible multiplicity le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_comm_of_irreducible_multiplicity_le_one : ∀ (H : Type) [Group H] [Finite H] (U : Subgroup H) (χ : H → ℂ), (∀ x ∈ U, ∀ y ∈ U, χ (x * y) = χ x * χ y) → χ 1 = 1 → (∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W), τ.IsIrreducible → finrank ℂ (eig τ (U : Set H) χ) ≤ 1) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ H V), ∃ e : Module.End ℂ V, e * e = e ∧ (∀ v ∈ eig τ (U : Set H) χ, e v = v) ∧ (∀ T : Module.End ℂ V, (∀ g, Commute T (τ g)) → Commute T e) ∧ ∀ g h : H, e * τ g * e * τ h * e = e * τ h * e * τ g * e := by sorry
