-- Prove2me | Theorems.hex_69.hex_27.Thm_GlobalTheory_HilbTensorRep_inner_update
-- name    : GlobalTheory.HilbTensorRep.inner_update
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:43.708609+00:00
-- url     : https://prove2.me/theorems/6927bbcd-4c33-5a23-8daf-32ba7d3ed646
-- title:
--   Hilb Tensor Rep: inner update
-- statement:
--   The Hilb Tensor Rep construction uses the inner update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L68-L75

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
variable [DecidableEq ι]

theorem GlobalTheory.HilbTensorRep.inner_update (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) (v : ι)
    (y x : ∀ i, H i) (a : H v) :
    ⟪tens y, tens (Function.update x v a)⟫_ℂ
      = ⟪y v, a⟫_ℂ * ∏ i ∈ Finset.univ.erase v, ⟪y i, x i⟫_ℂ := by sorry
