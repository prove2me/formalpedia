-- Prove2me | Theorems.hex_75.hex_57.Thm_GlobalTheory_T_parameters_separated_by_one
-- name    : GlobalTheory.T.parameters_separated_by_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:46:41.00461+00:00
-- url     : https://prove2.me/theorems/7557e350-8983-5342-a77d-bb20ef6883ab
-- title:
--   T: parameters separated by one
-- statement:
--   The T construction uses the parameters separated by one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSeparatedByOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSeparatedByOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSeparatedByOne
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSeparatedByOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parameters_separated_by_one : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool}, 0 < G.ga → (∀ i, 2 ≤ i → i < G.k → G.v (i + 1) + 2 ≤ G.v i) → 2 ≤ G.v G.k + G.b 1 → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → (∀ a i, mu i < lam a → mu i + 1 < lam a) ∧ ∀ a i, lam a ≠ mu i := by sorry
