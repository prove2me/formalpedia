-- Prove2me | Theorems.hex_c4.hex_f8.Thm_Formalism_L2_SG_Pf_BH_Model_cplx_step
-- name    : Formalism.L2.SG.Pf.BH.Model.cplx_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:11.063982+00:00
-- url     : https://prove2.me/theorems/c4f81719-5df2-5e51-b43f-b242ca6d2451
-- title:
--   Model: cplx step
-- statement:
--   The Model construction uses the cplx step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L79-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHModel.lean#L79-L121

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

theorem Formalism.L2.SG.Pf.BH.Model.cplx_step (m : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w : ℂ, ∫⁻ x : EuclideanSpace ℝ (Fin m), F (2 * ‖w‖ ^ 2 + ‖x‖ ^ 2) =
      2⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin (2 + m)), F (‖z‖ ^ 2) := by sorry
