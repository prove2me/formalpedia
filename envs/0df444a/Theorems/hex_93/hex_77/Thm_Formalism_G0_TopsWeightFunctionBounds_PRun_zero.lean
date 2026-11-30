-- Prove2me | Theorems.hex_93.hex_77.Thm_Formalism_G0_TopsWeightFunctionBounds_PRun_zero
-- name    : Formalism.G0.TopsWeightFunctionBounds.PRun_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:41:34.630545+00:00
-- url     : https://prove2.me/theorems/937709b8-a0c3-489b-a363-39813d093919
-- title:
--   Tops Weight Function Bounds: PRun zero
-- statement:
--   The Tops Weight Function Bounds construction uses the PRun zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L571-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L571-L573

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_3a.hex_f6.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.TopsWeightFunctionBounds

theorem Formalism.G0.TopsWeightFunctionBounds.PRun_zero (n : ℕ) (T : Finset ℕ) (L₂ b t d : ℕ) (u : Fin 0 → ℕ) : PRun n T L₂ b 0 t d u := by sorry
