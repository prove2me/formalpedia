-- Prove2me | Theorems.hex_b6.hex_be.Thm_Formalism_MainNotions_N_LocalShareBounds_wt_le_count
-- name    : Formalism.MainNotions.N.LocalShareBounds.wt_le_count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:13.316599+00:00
-- url     : https://prove2.me/theorems/b6be8513-093c-53dd-a2c1-3e09ac296214
-- title:
--   Local Share Bounds: wt le count
-- statement:
--   The Local Share Bounds construction uses the wt le count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L98-L111

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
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
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.N.LocalShareBounds.wt_le_count {eV : VecAt D} {CL : ℝ} (hCL : 0 ≤ CL) (hL : lawL D eV CL) (k : Fin 2) (v : D.nd.PlG k)
    (T : Finset (ZMod (D.host.g k))[X]) (hT : ∀ f ∈ T, IsLab D k f ∧ Squarefree f) (B : ℝ)
    (hB : (T.card : ℝ) ≤ B * (D.host.g k : ℝ) ^ D.R.r) :
    ∑ f ∈ T, wtOf D k (eV k v) f ≤ (1 + CL * D.R.r / D.host.g k) * B := by sorry
