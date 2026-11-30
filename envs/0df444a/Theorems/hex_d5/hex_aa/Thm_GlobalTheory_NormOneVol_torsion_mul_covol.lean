-- Prove2me | Theorems.hex_d5.hex_aa.Thm_GlobalTheory_NormOneVol_torsion_mul_covol
-- name    : GlobalTheory.NormOneVol.torsion_mul_covol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:43.434792+00:00
-- url     : https://prove2.me/theorems/d5aa4ed3-783a-5e12-8383-66ca3e51ba98
-- title:
--   Norm One Vol: torsion mul covol
-- statement:
--   The Norm One Vol construction uses the torsion mul covol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L364-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L364-L436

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
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}
open scoped Classical

theorem GlobalTheory.NormOneVol.torsion_mul_covol (hE : IsTotallyComplex E) (Λ : Submodule (𝓞 E) (Fin 1 → E))
    (h : Submodule.IsLattice E Λ) :
    (Units.torsionOrder E : ENNReal) *
      covol (autGL E 1 Λ) (haarGL E 1) {x | 1 ≤ detNorm E 1 x ∧ detNorm E 1 x < Real.exp 1} =
      volume (fundamentalCone.normLeOne E) := by sorry
