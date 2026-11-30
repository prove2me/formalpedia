-- Prove2me | Theorems.hex_93.hex_61.Thm_Formalism_L2_SG_Pf_BH_Model_euclid_prod
-- name    : Formalism.L2.SG.Pf.BH.Model.euclid_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:46:28.000514+00:00
-- url     : https://prove2.me/theorems/9361e9a2-4dc8-441f-ab1e-a0f065088cea
-- title:
--   Model: euclid prod
-- statement:
--   The Model construction uses the euclid prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L18-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L18-L59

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

theorem Formalism.L2.SG.Pf.BH.Model.euclid_prod (a b : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : EuclideanSpace ℝ (Fin a), ∫⁻ y : EuclideanSpace ℝ (Fin b), F (‖x‖ ^ 2 + ‖y‖ ^ 2) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (a + b)), F (‖z‖ ^ 2) := by sorry
