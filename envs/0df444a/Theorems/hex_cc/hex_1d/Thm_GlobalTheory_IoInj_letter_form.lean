-- Prove2me | Theorems.hex_cc.hex_1d.Thm_GlobalTheory_IoInj_letter_form
-- name    : GlobalTheory.IoInj.letter_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:26.701986+00:00
-- url     : https://prove2.me/theorems/cc1d0168-ce52-55bb-801e-3c589411679f
-- title:
--   Io Inj: letter form
-- statement:
--   The Io Inj construction uses the letter form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L38-L54

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries

theorem GlobalTheory.IoInj.letter_form {O ι : Type} [CommRing O] [DecidableEq ι] (ϖ : O) (hO : ∀ a, IsUnit a ∨ ϖ ∣ a)
    (a : ι → O⟦X⟧) (i : ι) :
    (∃ b, Pi.single i 1 * a = (fun _ => C ϖ) * b) ∨ ∃ (b : ι → O⟦X⟧) (k : ℕ) (u : ι → O⟦X⟧), IsUnit u ∧
      Pi.single i 1 * a = (fun _ => C ϖ) * b + (fun _ => X) ^ k * u * Pi.single i 1 := by sorry
