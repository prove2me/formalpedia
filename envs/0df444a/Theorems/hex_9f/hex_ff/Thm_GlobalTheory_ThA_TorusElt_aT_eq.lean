-- Prove2me | Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
-- name    : GlobalTheory.ThA.TorusElt.aT_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:33:07.072973+00:00
-- url     : https://prove2.me/theorems/9fff2c5a-796e-409f-b54e-6f3f865ae59b
-- title:
--   Torus Elt: a T eq
-- statement:
--   The Torus Elt construction uses the a T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L14-L14

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section

theorem GlobalTheory.ThA.TorusElt.aT_eq (k r : ℕ) (α : ℂ) : aT k r α = Matrix.diagonal (dg k r α) := by sorry
