-- Prove2me | Theorems.hex_4f.hex_9f.Thm_GlobalTheory_HilbTensorRep_tensor_rep
-- name    : GlobalTheory.HilbTensorRep.tensor_rep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:31.638028+00:00
-- url     : https://prove2.me/theorems/4f9fc2c5-302b-49e0-96f4-93087ca9b7d8
-- title:
--   Hilb Tensor Rep: tensor rep
-- statement:
--   The Hilb Tensor Rep construction uses the tensor rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L247-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L247-L332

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
variable {G : ι → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* (H i →L[ℂ] H i)}
  {σs : (∀ i, G i) → (Hs →L[ℂ] Hs)}
omit [DecidableEq ι]

theorem GlobalTheory.HilbTensorRep.tensor_rep [∀ i, CompleteSpace (H i)] [CompleteSpace Hs] [∀ i, TopologicalSpace (G i)]
    (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs))
    (hs : ∀ g x, σs g (tens x) = tens fun i => π i (g i) (x i))
    (hn : ∀ i g a, ‖π i g a‖ = ‖a‖) (hc : ∀ i a, Continuous fun g => π i g a)
    (hirr : ∀ i, ∀ S : Submodule ℂ (H i), IsClosed (S : Set (H i)) →
      (∀ g, ∀ v ∈ S, π i g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    σs 1 = 1 ∧ (∀ g h, σs (g * h) = σs g * σs h) ∧ (∀ g u, ‖σs g u‖ = ‖u‖) ∧
      (∀ u, Continuous fun g => σs g u) ∧ ∀ S : Submodule ℂ Hs, IsClosed (S : Set Hs) →
        (∀ g, ∀ u ∈ S, σs g u ∈ S) → S = ⊥ ∨ S = ⊤ := by sorry
