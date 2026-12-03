-- Prove2me | Theorems.hex_7c.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_sum_log_emb
-- name    : Formalism.L2.GlobalTheoryTheory.sum_log_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:54.081293+00:00
-- url     : https://prove2.me/theorems/7cb3e3a8-ac31-5ba4-9b9e-73760f0ba365
-- title:
--   Global Theory Theory: sum log emb
-- statement:
--   The Global Theory Theory construction uses the sum log emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L42-L59

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField
variable {M : Type*} [Field M] [NumberField M]

theorem Formalism.L2.GlobalTheoryTheory.sum_log_emb (a : 𝓞 M) (ha : a ≠ 0) :
    ∑ ρ : M →ₐ[ℚ] ℂ, Real.log (‖ρ (a : M)‖ ^ 2) = 2 * Real.log ((Algebra.norm ℤ a).natAbs : ℝ) := by sorry
