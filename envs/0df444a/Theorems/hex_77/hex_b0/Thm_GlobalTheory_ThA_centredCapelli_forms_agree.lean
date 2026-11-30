-- Prove2me | Theorems.hex_77.hex_b0.Thm_GlobalTheory_ThA_centredCapelli_forms_agree
-- name    : GlobalTheory.ThA.centredCapelli_forms_agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:57:24.468143+00:00
-- url     : https://prove2.me/theorems/77b0aeb3-90ec-5cd7-9881-366e41abc8b9
-- title:
--   Th A: centred Capelli forms agree
-- statement:
--   The Th A construction uses the centred Capelli forms agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgree.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CentredCapelliOperatorFormsAgree.lean#L18-L33

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_af.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentredCapelliOperatorFormsAgree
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

theorem GlobalTheory.ThA.centredCapelli_forms_agree :
    ∀ (k r : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (Y : ℂ) (F : B.Mat k r → V),
      Q.CV k r Y F = PI.CapelliEig.capC (k := k) (r := r) Y F ∧
        Q.CV k r Y F = Formalism.MainNotions.S.capC (k := k) (r := r) Y F := by sorry
