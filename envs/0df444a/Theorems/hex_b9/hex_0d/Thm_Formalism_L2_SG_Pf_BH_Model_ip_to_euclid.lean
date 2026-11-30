-- Prove2me | Theorems.hex_b9.hex_0d.Thm_Formalism_L2_SG_Pf_BH_Model_ip_to_euclid
-- name    : Formalism.L2.SG.Pf.BH.Model.ip_to_euclid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:11.278752+00:00
-- url     : https://prove2.me/theorems/b90df6d5-2a53-5ee1-a9f1-ee910eadfd46
-- title:
--   Model: ip to euclid
-- statement:
--   The Model construction uses the ip to euclid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L69-L77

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

theorem Formalism.L2.SG.Pf.BH.Model.ip_to_euclid (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (F : ℝ → ℝ≥0∞) :
    ∫⁻ y : E, F (‖y‖ ^ 2) = ∫⁻ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), F (‖x‖ ^ 2) := by sorry
