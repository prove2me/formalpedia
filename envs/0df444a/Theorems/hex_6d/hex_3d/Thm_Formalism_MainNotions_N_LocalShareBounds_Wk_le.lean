-- Prove2me | Theorems.hex_6d.hex_3d.Thm_Formalism_MainNotions_N_LocalShareBounds_Wk_le
-- name    : Formalism.MainNotions.N.LocalShareBounds.Wk_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:46.324124+00:00
-- url     : https://prove2.me/theorems/6d3d2777-ea88-59b8-b0ac-c9d022d335dc
-- title:
--   Local Share Bounds: Wk le
-- statement:
--   The Local Share Bounds construction uses the Wk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L81-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L81-L219

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.N.LocalShareBounds.Wk_le (D : D7) (CL : ℝ) (k : Fin 2) (hCL : 0 ≤ CL) (hr : (100 : ℝ) ≤ D.R.r)
    (hg : (2 : ℝ) ^ 12 ≤ D.host.g k) (hCLg : CL * (D.R.r : ℝ) ^ 2 ≤ D.host.g k) :
    Wk D CL k ≤ 65 * br2 D (1 / 5) 0 := by sorry
