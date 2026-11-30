-- Prove2me | Theorems.hex_81.hex_90.Thm_Formalism_MainNotions_LemmaBAlt_mem_span_words_of_valuation_bounds
-- name    : Formalism.MainNotions.LemmaBAlt.mem_span_words_of_valuation_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:50:58.531662+00:00
-- url     : https://prove2.me/theorems/81906005-9b2a-5848-9bbc-f67e58f371cd
-- title:
--   Lemma BAlt: mem span words of valuation bounds
-- statement:
--   The Lemma BAlt construction uses the mem span words of valuation bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L278-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L278-L295

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.mem_span_words_of_valuation_bounds (D : Formalism.BasicNotions.D7) (hV : ValuationsAdditive D) (h17 : PathBasisOverRing D) (h18 : FirstLettersLowerSet D) [NeZero n]
    (F : Type) [Field F] (th M : Fin N → ℤ) {G : MvPolynomial (Fin N × Fin n) F} (hG : G ∈ Pol F n B)
    (hc : ∀ i : Fin N, ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧
      lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)) :
    G ∈ Submodule.span F (columnWord LL B F '' {x | ∀ i : Fin N, th i ≤ x.1.1.mu i.succ (lastIdx n) ∧
      x.1.1.mu i.succ 0 ≤ M i}) := by sorry
