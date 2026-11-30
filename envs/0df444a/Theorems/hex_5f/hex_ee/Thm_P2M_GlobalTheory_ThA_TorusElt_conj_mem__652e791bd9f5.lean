-- Prove2me | Theorems.hex_5f.hex_ee.Thm_P2M_GlobalTheory_ThA_TorusElt_conj_mem__652e791bd9f5
-- name    : P2M_GlobalTheory_ThA_TorusElt_conj_mem__652e791bd9f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:09.458125+00:00
-- url     : https://prove2.me/theorems/5feea3c5-cbcd-49f3-be2b-5b3209a9c094
-- title:
--   P2 M Global Theory Th A Torus Elt conj mem  652e791bd9f5: P2 M Global Theory Th A Torus Elt conj mem  652e791bd9f5
-- statement:
--   The P2 M Global Theory Th A Torus Elt conj mem  652e791bd9f5 construction uses the P2 M Global Theory Th A Torus Elt conj mem  652e791bd9f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L127-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L127-L134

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

theorem P2M_GlobalTheory_ThA_TorusElt_conj_mem__652e791bd9f5 (hα : α ≠ 0) {n : B.Mat k r} (hn : n ∈ Nset k r) :
    (aT k r α)⁻¹ * n * aT k r α ∈ Nset k r := by sorry

alias «GlobalTheory».«ThA».«TorusElt».«conj_mem'» := P2M_GlobalTheory_ThA_TorusElt_conj_mem__652e791bd9f5
