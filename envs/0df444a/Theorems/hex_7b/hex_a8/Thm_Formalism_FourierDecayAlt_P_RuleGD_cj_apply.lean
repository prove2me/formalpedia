-- Prove2me | Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
-- name    : Formalism.FourierDecayAlt.P.RuleGD.cj_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:52:33.879859+00:00
-- url     : https://prove2.me/theorems/7ba80f65-1e65-4927-a6b2-bbfaac02cfd1
-- title:
--   Rule GD: cj apply
-- statement:
--   The Rule GD construction uses the cj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RuleGD.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RuleGD.lean#L21-L21

import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RuleGD
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Matrix
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
variable (g gi : A) (h : g * gi = 1) (h' : gi * g = 1)

theorem Formalism.FourierDecayAlt.P.RuleGD.cj_apply (x : A) : cj g gi h h' x = gi * x * g := by sorry
