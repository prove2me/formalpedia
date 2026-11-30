-- Prove2me | Theorems.hex_4e.hex_c4.Thm_Formalism_L2_SG_Pf_BH_Model_norm_sq_euclid
-- name    : Formalism.L2.SG.Pf.BH.Model.norm_sq_euclid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:04.881999+00:00
-- url     : https://prove2.me/theorems/4ec4fb64-2a9c-5d92-965c-31657a3bf767
-- title:
--   Model: norm sq euclid
-- statement:
--   The Model construction uses the norm sq euclid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L13-L16

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model

theorem Formalism.L2.SG.Pf.BH.Model.norm_sq_euclid {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ^ 2 = ∑ i, (WithLp.ofLp x i) ^ 2 := by sorry
