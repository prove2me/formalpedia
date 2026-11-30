-- Prove2me | Theorems.hex_50.hex_a4.Thm_GlobalTheory_GLm_Stages_inMir_of_inR
-- name    : GlobalTheory.GLm.Stages.inMir_of_inR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:41:29.260034+00:00
-- url     : https://prove2.me/theorems/50a466b1-9202-531a-a3e6-b108513641cc
-- title:
--   Stages: in Mir of in R
-- statement:
--   The Stages construction uses the in Mir of in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L233-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L233-L234

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Stages.inMir_of_inR {i n : ℕ} (h : i < n) {M : Mt g n} (hM : InR i M) : InMir M := by sorry
