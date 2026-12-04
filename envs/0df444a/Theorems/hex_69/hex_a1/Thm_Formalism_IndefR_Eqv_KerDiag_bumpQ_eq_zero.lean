-- Prove2me | Theorems.hex_69.hex_a1.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_eq_zero
-- name    : Formalism.IndefR.Eqv.KerDiag.bumpQ_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:56:32.477405+00:00
-- url     : https://prove2.me/theorems/69a1404b-3007-53b4-aee0-d0cee716bbfc
-- title:
--   Ker Diag: bump Q eq zero
-- statement:
--   The Ker Diag construction uses the bump Q eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L57-L70

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem Formalism.IndefR.Eqv.KerDiag.bumpQ_eq_zero {r : ℝ} (hr : 0 < r) {m : Matrix (Fin n) (Fin n) ℂ} (hm : r ≤ ‖m - 1‖) : bumpQ r m = 0 := by sorry
