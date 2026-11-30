-- Prove2me | Theorems.hex_8f.hex_12.Thm_GlobalTheory_NormOneVol_mem_autGL_iff
-- name    : GlobalTheory.NormOneVol.mem_autGL_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:59:49.795753+00:00
-- url     : https://prove2.me/theorems/8f127894-70a4-5edb-87fb-9a1a86015511
-- title:
--   Norm One Vol: mem aut GL iff
-- statement:
--   The Norm One Vol construction uses the mem aut GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L258-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L258-L285

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable {E : Type} [Field E] [NumberField E]
open scoped nonZeroDivisors

theorem GlobalTheory.NormOneVol.mem_autGL_iff (Λ : Submodule (𝓞 E) (Fin 1 → E)) (h : Submodule.IsLattice E Λ) (x : MatInf E 1) :
    x ∈ autGL E 1 Λ ↔ ∃ u : (𝓞 E)ˣ, ∀ w a b, x w a b = w.embedding ((u : 𝓞 E) : E) := by sorry
