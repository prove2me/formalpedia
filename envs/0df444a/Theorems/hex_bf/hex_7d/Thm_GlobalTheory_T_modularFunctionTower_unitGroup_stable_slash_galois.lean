-- Prove2me | Theorems.hex_bf.hex_7d.Thm_GlobalTheory_T_modularFunctionTower_unitGroup_stable_slash_galois
-- name    : GlobalTheory.T.modularFunctionTower_unitGroup_stable_slash_galois
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:57:44.047131+00:00
-- url     : https://prove2.me/theorems/bf7d4a0d-8c7f-5b93-943a-8663c5ce1712
-- title:
--   T: modular Function Tower unit Group stable slash galois
-- statement:
--   The T construction uses the modular Function Tower unit Group stable slash galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionTowerUnitGroupStableSlashGaloisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionTowerUnitGroupStableSlashGaloisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGalois
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modularFunctionTower_unitGroup_stable_slash_galois : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (m : ℕ) (f : X.Kˣ), f ∈ X.Un m → (∀ (g : GQ) (u : X.Kˣ), (u : X.K) = X.sl g (f : X.K) → u ∈ X.Un m) ∧ ∀ (s : Ω ≃ₐ[ℚ] Ω) (u : X.Kˣ), (u : X.K) = X.gal s (f : X.K) → u ∈ X.Un m := by sorry
