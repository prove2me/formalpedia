-- Prove2me | Theorems.hex_a6.hex_7c.Thm_GlobalTheory_T_harish_chandra_param_of_even
-- name    : GlobalTheory.T.harish_chandra_param_of_even
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:58.613577+00:00
-- url     : https://prove2.me/theorems/a67c6b07-6733-41a7-859b-3048e5cc49ea
-- title:
--   T: harish chandra param of even
-- statement:
--   The T construction uses the harish chandra param of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarishChandraParamOfEvenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarishChandraParamOfEvenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraParamOfEven
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraParamOfEvenStatement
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

theorem GlobalTheory.T.harish_chandra_param_of_even : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool}, Even G.k → Even G.m → n + 1 = G.k + G.m → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → Formalism.QuantumDeterminants.IsHCParam lam ∧ Formalism.QuantumDeterminants.IsHCParam mu := by sorry
