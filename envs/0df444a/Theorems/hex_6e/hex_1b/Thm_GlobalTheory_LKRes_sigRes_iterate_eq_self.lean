-- Prove2me | Theorems.hex_6e.hex_1b.Thm_GlobalTheory_LKRes_sigRes_iterate_eq_self
-- name    : GlobalTheory.LKRes.sigRes_iterate_eq_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:26:13.986356+00:00
-- url     : https://prove2.me/theorems/6e1b94b0-7494-5943-a874-e8b9612e2dbc
-- title:
--   LKRes: sig Res iterate eq self
-- statement:
--   The LKRes construction uses the sig Res iterate eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigResIterateEqSelf.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigResIterateEqSelf.lean#L18-L23

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorUnramifiedFrobTwistIterateDegreeStatement
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes

theorem GlobalTheory.LKRes.sigRes_iterate_eq_self : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ), 0 < r → ∀ g : GL (Fin n) (KQ p K r), (⇑(sigRes p K n r))^[r] g = g := by sorry
