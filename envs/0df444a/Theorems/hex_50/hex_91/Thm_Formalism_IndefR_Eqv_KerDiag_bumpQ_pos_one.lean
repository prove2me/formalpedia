-- Prove2me | Theorems.hex_50.hex_91.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_pos_one
-- name    : Formalism.IndefR.Eqv.KerDiag.bumpQ_pos_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:29.341898+00:00
-- url     : https://prove2.me/theorems/50918c6f-0d57-5f9a-a5e6-ee49e368a619
-- title:
--   Ker Diag: bump Q pos one
-- statement:
--   The Ker Diag construction uses the bump Q pos one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L51-L55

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

theorem Formalism.IndefR.Eqv.KerDiag.bumpQ_pos_one {r : ℝ} : 0 < bumpQ (n := n) r 1 := by sorry
