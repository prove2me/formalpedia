-- Prove2me | Theorems.hex_ad.hex_97.Thm_GlobalTheory_CongIndex_exists_end
-- name    : GlobalTheory.CongIndex.exists_end
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:45.078133+00:00
-- url     : https://prove2.me/theorems/ad97b602-8c47-5700-a2da-10ffa10430c6
-- title:
--   Cong Index: exists end
-- statement:
--   The Cong Index construction uses the exists end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L63-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L63-L89

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongIndex
variable {O A L n : Type} [CommRing O] [CommRing A] [Algebra O A] [Fintype n] [DecidableEq n]
  [AddCommGroup L] [Module O L] (S : Subring A) (ι : L →ₗ[O] (n → A)) (a : A)

theorem GlobalTheory.CongIndex.exists_end [Module.Projective O L] (hO : ∀ o : O, algebraMap O A o ∈ S)
    (hS : ∀ s ∈ S, ∃ o : O, ∃ w ∈ S, s = algebraMap O A o + a * w) (ha : a ∈ S)
    (x : Matrix n n A) (hx : ∀ y ∈ Submodule.span S (Set.range ι), x *ᵥ y ∈ Submodule.span S (Set.range ι)) :
    ∃ φ : L →ₗ[O] L, ∀ l, ∃ z ∈ Submodule.span S (Set.range ι), x *ᵥ ι l = ι (φ l) + a • z := by sorry
