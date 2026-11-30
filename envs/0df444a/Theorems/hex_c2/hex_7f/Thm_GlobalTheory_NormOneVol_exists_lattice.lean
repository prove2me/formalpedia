-- Prove2me | Theorems.hex_c2.hex_7f.Thm_GlobalTheory_NormOneVol_exists_lattice
-- name    : GlobalTheory.NormOneVol.exists_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:50.527688+00:00
-- url     : https://prove2.me/theorems/c27ffeb5-c192-5f55-8912-49d514ddb3f5
-- title:
--   Norm One Vol: exists lattice
-- statement:
--   The Norm One Vol construction uses the exists lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L186-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L186-L204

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

theorem GlobalTheory.NormOneVol.exists_lattice (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    ∃ Λ : Submodule (𝓞 E) (Fin 1 → E), Submodule.IsLattice E Λ ∧
      ∀ y, y ∈ Λ ↔ y 0 ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by sorry
