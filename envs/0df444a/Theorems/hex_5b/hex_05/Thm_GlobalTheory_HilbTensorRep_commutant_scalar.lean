-- Prove2me | Theorems.hex_5b.hex_05.Thm_GlobalTheory_HilbTensorRep_commutant_scalar
-- name    : GlobalTheory.HilbTensorRep.commutant_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:46.969148+00:00
-- url     : https://prove2.me/theorems/5b059b41-8e0b-5d5f-9e03-3d922c00469c
-- title:
--   Hilb Tensor Rep: commutant scalar
-- statement:
--   The Hilb Tensor Rep construction uses the commutant scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L157-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L157-L243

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

theorem GlobalTheory.HilbTensorRep.commutant_scalar [∀ i, CompleteSpace (H i)] [CompleteSpace Hs]
    (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs))
    (hs : ∀ g x, σs g (tens x) = tens fun i => π i (g i) (x i))
    (hn : ∀ i g a, ‖π i g a‖ = ‖a‖)
    (hirr : ∀ i, ∀ S : Submodule ℂ (H i), IsClosed (S : Set (H i)) →
      (∀ g, ∀ v ∈ S, π i g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : Hs →L[ℂ] Hs) (hT : ∀ g u, σs g (T u) = T (σs g u)) :
    ∃ c : ℂ, T = c • (1 : Hs →L[ℂ] Hs) := by sorry
