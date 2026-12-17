-- Prove2me | Theorems.hex_95.hex_b2.Thm_GlobalTheory_T_norm_sq_semilinear_le_latticeFrame_norm_sq
-- name    : GlobalTheory.T.norm_sq_semilinear_le_latticeFrame_norm_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:32:22.6902+00:00
-- url     : https://prove2.me/theorems/95b20cd4-9f6d-5b59-bbeb-44512f659494
-- title:
--   T: norm sq semilinear le lattice Frame norm sq
-- statement:
--   The T construction uses the norm sq semilinear le lattice Frame norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSqSemilinearLeLatticeFrameNormSqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSqSemilinearLeLatticeFrameNormSqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqSemilinearLeLatticeFrameNormSq
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_8d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqSemilinearLeLatticeFrameNormSqStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_sq_semilinear_le_latticeFrame_norm_sq : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (Nm : (K →+* ℂ) → V → ℝ) (W : Submodule (𝓞 K) V) (N n : ℕ) (b : Module.Basis (Fin N) K V) (g : Matrix (Fin N) (Fin n) K) (A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (c : Matrix (Fin n) (Fin N) K) (gw : Fin n → W) (σ : K →+* ℂ) (ℓ : W → ℂ), GlobalTheory.CompHt.IsFrame Nm W b g A → (∀ k, (gw k : V) = ∑ j, g j k • b j) → (∀ j, b j = ∑ k, c k j • (gw k : V)) → (∀ (m : ℕ) (β : Fin m → 𝓞 K) (u : Fin m → W) (x : W), (x : V) = ∑ k, β k • (u k : V) → ℓ x = ∑ k, σ (β k : K) * ℓ (u k)) → ∀ x : W, ‖ℓ x‖ ^ 2 ≤ Nm σ x ^ 2 * ∑ a, ‖∑ k, (∑ m, σ (c k m) * A σ m a) * ℓ (gw k)‖ ^ 2 := by sorry
