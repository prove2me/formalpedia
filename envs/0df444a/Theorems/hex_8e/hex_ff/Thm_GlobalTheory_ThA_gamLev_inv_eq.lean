-- Prove2me | Theorems.hex_8e.hex_ff.Thm_GlobalTheory_ThA_gamLev_inv_eq
-- name    : GlobalTheory.ThA.gamLev_inv_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:40.56601+00:00
-- url     : https://prove2.me/theorems/8eff8a7e-bf5a-5bfe-9c50-a94138961877
-- title:
--   Th A: gam Lev inv eq
-- statement:
--   The Th A construction uses the gam Lev inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselEnergyNormalisedFrameChange.lean#L47-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselEnergyNormalisedFrameChange.lean#L47-L68

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionEqScalarSqNormalisedBesselTorusConStatement
import Definitions.hex_3e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementPropertiesStatement
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselEnergyNormalisedFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA

theorem GlobalTheory.ThA.gamLev_inv_eq (k r : ℕ) (t : ℝ) (ht : 0 < t) :
    (D.GamLev k r t⁻¹ 1 0)⁻¹ = (∏ a : Fin r, ((t ^ (2 * (r - a.val))) ^ (2 * (Mdim k r a - 2)))⁻¹) *
      ∏ a : Fin r, ((t ^ (2 * (r - a.val))) ^ 2)⁻¹ := by sorry
