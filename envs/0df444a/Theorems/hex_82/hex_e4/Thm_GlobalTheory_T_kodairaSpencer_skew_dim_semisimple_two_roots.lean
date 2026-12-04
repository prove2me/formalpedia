-- Prove2me | Theorems.hex_82.hex_e4.Thm_GlobalTheory_T_kodairaSpencer_skew_dim_semisimple_two_roots
-- name    : GlobalTheory.T.kodairaSpencer_skew_dim_semisimple_two_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:59.270387+00:00
-- url     : https://prove2.me/theorems/82e41038-a5d0-5a4e-aaa9-a79a0f345b30
-- title:
--   T: kodaira Spencer skew dim semisimple two roots
-- statement:
--   The T construction uses the kodaira Spencer skew dim semisimple two roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerSkewDimSemisimpleTwoRootsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerSkewDimSemisimpleTwoRootsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_77.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerSkewDimSemisimpleTwoRoots
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerSkewDimSemisimpleTwoRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UPel.Sm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kodairaSpencer_skew_dim_semisimple_two_roots : ∀ (k : Type) (H : Type 1) (O : Type) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H] [Ring O] (ρ : O →+* Module.End k H) (st : O → O) (φ : LinearMap.BilinForm k H) (Fil Z : Submodule k H) (w : O) (r r' : k) (d : ℕ), Function.Surjective st → (∀ b x y, φ (ρ b x) y = φ x (ρ (st b) y)) → (∀ x y, φ x y = -φ y x) → (∀ x, (∀ y, φ x y = 0) → x = 0) → (∀ x ∈ Fil, ∀ y ∈ Fil, φ x y = 0) → 2 * Module.finrank k Fil = Module.finrank k H → (∀ a, ∀ x ∈ Fil, ρ a x ∈ Fil) → (∀ a, ρ w * ρ a = ρ a * ρ w) → (ρ w - r • 1) * (ρ w - r' • 1) = 0 → r ≠ r' → (∀ x y, φ (ρ w x) y = φ x ((r + r') • y - ρ w y)) → Z ≤ LinearMap.range (ρ w - r' • 1) → KSDim ρ 0 (Fil ⊔ LinearMap.range (ρ w - r • 1)) Z d → KSDim ρ φ Fil Z d := by sorry
