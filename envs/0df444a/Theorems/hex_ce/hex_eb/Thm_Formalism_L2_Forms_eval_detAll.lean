-- Prove2me | Theorems.hex_ce.hex_eb.Thm_Formalism_L2_Forms_eval_detAll
-- name    : Formalism.L2.Forms.eval_detAll
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:23:16.837578+00:00
-- url     : https://prove2.me/theorems/ceeb9841-232c-5cda-951f-6cb1fb0f74e6
-- title:
--   Forms: eval det All
-- statement:
--   The Forms construction uses the eval det All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrInj.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrInj.lean#L14-L22

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Forms.eval_detAll (x : ι × Fin n × Fin n → ℂ) :
    eval x (detAll ι n) = ∏ τ, (Matrix.of fun a b => x (τ, a, b)).det := by sorry
