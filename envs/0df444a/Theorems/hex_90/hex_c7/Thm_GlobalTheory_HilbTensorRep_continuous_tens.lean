-- Prove2me | Theorems.hex_90.hex_c7.Thm_GlobalTheory_HilbTensorRep_continuous_tens
-- name    : GlobalTheory.HilbTensorRep.continuous_tens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:37.661047+00:00
-- url     : https://prove2.me/theorems/90c7a05a-920f-5c18-a24c-76858ca05190
-- title:
--   Hilb Tensor Rep: continuous tens
-- statement:
--   The Hilb Tensor Rep construction uses the continuous tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L46-L64

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}

theorem GlobalTheory.HilbTensorRep.continuous_tens (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) :
    Continuous tens := by sorry
