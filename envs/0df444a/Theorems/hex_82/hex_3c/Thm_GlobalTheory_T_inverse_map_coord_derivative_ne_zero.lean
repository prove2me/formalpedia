-- Prove2me | Theorems.hex_82.hex_3c.Thm_GlobalTheory_T_inverse_map_coord_derivative_ne_zero
-- name    : GlobalTheory.T.inverse_map_coord_derivative_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:50.504098+00:00
-- url     : https://prove2.me/theorems/823c9e0c-d587-56e7-affa-3d852d307146
-- title:
--   T: inverse map coord derivative ne zero
-- statement:
--   The T construction uses the inverse map coord derivative ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseMapCoordDerivativeNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseMapCoordDerivativeNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZero
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inverse_map_coord_derivative_ne_zero : ∀ {e : ℕ} (T S : (Fin e → ℂ) → (Fin e → ℂ)) (z0 : Fin e → ℂ) (j k : Fin e), DifferentiableAt ℂ T z0 → DifferentiableAt ℂ S (T z0) → S (T z0) = z0 → (∀ᶠ w in 𝓝 (T z0), T (S w) = w) → z0 k = 0 → (∀ᶠ z in 𝓝 z0, z k = 0 → T z j = 0) → fderiv ℂ (fun z => T z j) z0 (Pi.single k 1) ≠ 0 := by sorry
