-- Prove2me | Theorems.hex_c4.hex_4c.Thm_GlobalTheory_ThA_TorusElt_ell_conj
-- name    : GlobalTheory.ThA.TorusElt.ell_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:51.226134+00:00
-- url     : https://prove2.me/theorems/c44c54ae-351c-5fc7-be4b-45254d313998
-- title:
--   Torus Elt: ell conj
-- statement:
--   The Torus Elt construction uses the ell conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L136-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L136-L158

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_46.hex_38.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_ell_conj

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

theorem GlobalTheory.ThA.TorusElt.ell_conj (hα : α ≠ 0) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (n : B.Mat k r) :
    ell k r z (aT k r α * n * (aT k r α)⁻¹) = α * ell k r z n := by sorry
