-- Prove2me | Theorems.hex_b6.hex_fc.Thm_GlobalTheory_ConjPlace_exists_small_not_conj
-- name    : GlobalTheory.ConjPlace.exists_small_not_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:14:04.70157+00:00
-- url     : https://prove2.me/theorems/b6fc8a16-f6c9-5c26-8e5e-f5ad588022fd
-- title:
--   Conj Place: exists small not conj
-- statement:
--   The Conj Place construction uses the exists small not conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L46-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L46-L106

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_a2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplit
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.ConjPlace

theorem GlobalTheory.ConjPlace.exists_small_not_conj {E : Type} [Field E] [CharZero E] (K : IntermediateField ℚ E) (φ : E →+* ℂ) (c : E ≃ₐ[ℚ] E)
    (d q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hj : jacobiSym (-(d : ℤ)) q = 1) (ι : ℂ ≃+* ℂ_[q])
    (s : K) (hs : s * s = -(d : K)) (hc : c (algebraMap K E s) = -algebraMap K E s) :
    ∃ y : 𝓞 K, ‖ι (φ ((y : K) : E))‖ < 1 ∧ 1 ≤ ‖ι (φ (c ((y : K) : E)))‖ := by sorry
