-- Prove2me | Theorems.hex_77.hex_bf.Thm_GlobalTheory_SchwartzHadamard_norm_iteratedFDeriv_comp_le
-- name    : GlobalTheory.SchwartzHadamard.norm_iteratedFDeriv_comp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:56.263225+00:00
-- url     : https://prove2.me/theorems/77bfd853-ed43-53a3-b78d-cdaadfbd2766
-- title:
--   Schwartz Hadamard: norm iterated FDeriv comp le
-- statement:
--   The Schwartz Hadamard construction uses the norm iterated FDeriv comp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L113-L123

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArchSch
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
open GlobalTheory GlobalTheory.SchwartzHadamard
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem GlobalTheory.SchwartzHadamard.norm_iteratedFDeriv_comp_le (e : A →L[ℝ] B) (he : ‖e‖ ≤ 1) (f : 𝓢(B, ℂ)) (i : ℕ) (x : A) :
    ‖iteratedFDeriv ℝ i (fun y => f (e y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (e x)‖ := by sorry
