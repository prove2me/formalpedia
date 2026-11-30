-- Prove2me | Theorems.hex_51.hex_ae.Thm_P2M_GlobalTheory_ThA_TorusElt_conj_apply__273519c0ba23
-- name    : P2M_GlobalTheory_ThA_TorusElt_conj_apply__273519c0ba23
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:04.039314+00:00
-- url     : https://prove2.me/theorems/51ae9f1d-7978-5797-8864-c2f5b5681f5d
-- title:
--   P2 M Global Theory Th A Torus Elt conj apply  273519c0ba23: P2 M Global Theory Th A Torus Elt conj apply  273519c0ba23
-- statement:
--   The P2 M Global Theory Th A Torus Elt conj apply  273519c0ba23 construction uses the P2 M Global Theory Th A Torus Elt conj apply  273519c0ba23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L47-L49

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

theorem P2M_GlobalTheory_ThA_TorusElt_conj_apply__273519c0ba23 (hα : α ≠ 0) (n : B.Mat k r) (i j : Fin (2 * r + k + 1)) :
    ((aT k r α)⁻¹ * n * aT k r α) i j = (dg k r α i)⁻¹ * n i j * dg k r α j := by sorry

alias «GlobalTheory».«ThA».«TorusElt».«conj_apply'» := P2M_GlobalTheory_ThA_TorusElt_conj_apply__273519c0ba23
