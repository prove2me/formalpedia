-- Prove2me | Theorems.hex_d4.hex_6e.Thm_GlobalTheory_HilbTensorRep_inner_inv_loc
-- name    : GlobalTheory.HilbTensorRep.inner_inv_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:41.614042+00:00
-- url     : https://prove2.me/theorems/d46eeac6-7a09-5245-9f9b-01e6cfbbe0ee
-- title:
--   Hilb Tensor Rep: inner inv loc
-- statement:
--   The Hilb Tensor Rep construction uses the inner inv loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L118-L125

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
omit [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.HilbTensorRep.inner_inv_loc (hn : ∀ i g a, ‖π i g a‖ = ‖a‖) (i : ι) (g : G i) (a b : H i) :
    ⟪b, π i g⁻¹ a⟫_ℂ = ⟪π i g b, a⟫_ℂ := by sorry
