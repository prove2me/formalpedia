-- Prove2me | Theorems.hex_4a.hex_e0.Thm_GlobalTheory_HilbTensorRep_ext_op
-- name    : GlobalTheory.HilbTensorRep.ext_op
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:47:53.284527+00:00
-- url     : https://prove2.me/theorems/4ae0979d-1a37-4703-ac94-581049141f46
-- title:
--   Hilb Tensor Rep: ext op
-- statement:
--   The Hilb Tensor Rep construction uses the ext op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L33-L34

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
omit [Fintype ι] [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

theorem GlobalTheory.HilbTensorRep.ext_op (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs)) {A A' : Hs →L[ℂ] Hs}
    (h : ∀ x, A (tens x) = A' (tens x)) : A = A' := by sorry
