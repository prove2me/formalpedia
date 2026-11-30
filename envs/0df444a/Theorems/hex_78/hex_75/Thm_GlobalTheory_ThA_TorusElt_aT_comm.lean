-- Prove2me | Theorems.hex_78.hex_75.Thm_GlobalTheory_ThA_TorusElt_aT_comm
-- name    : GlobalTheory.ThA.TorusElt.aT_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:27.813166+00:00
-- url     : https://prove2.me/theorems/7875d00b-0c1a-5b70-8dc2-2ec92c869d9c
-- title:
--   Torus Elt: a T comm
-- statement:
--   The Torus Elt construction uses the a T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L82-L98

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
variable {k r : ℕ} {α : ℂ}

theorem GlobalTheory.ThA.TorusElt.aT_comm {z : Fin (2 * r + k + 1) → ℂ} {h : B.Mat k r} (hh : h ∈ UWset k r z) :
    aT k r α * h = h * aT k r α := by sorry
