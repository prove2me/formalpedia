-- Prove2me | Theorems.hex_91.hex_0a.Thm_GlobalTheory_Amp_LenCont_lA_Sg_continuousOn
-- name    : GlobalTheory.Amp.LenCont.lA_Sg_continuousOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:01:05.055316+00:00
-- url     : https://prove2.me/theorems/910a4242-e073-490e-8f93-218a5db280d8
-- title:
--   Len Cont: l A Sg continuous On
-- statement:
--   The Len Cont construction uses the l A Sg continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousOnMajorantFlagLengths.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousOnMajorantFlagLengths.lean#L93-L99

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LenCont

theorem GlobalTheory.Amp.LenCont.lA_Sg_continuousOn : ∀ (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)),
    (∀ a, ContinuousOn (fun x => lA k r z x a) (GG k r)) ∧ ContinuousOn (Sg k r z) (GG k r) := by sorry
