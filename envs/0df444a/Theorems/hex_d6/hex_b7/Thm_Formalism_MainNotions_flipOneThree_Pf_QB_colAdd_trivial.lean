-- Prove2me | Theorems.hex_d6.hex_b7.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_colAdd_trivial
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.colAdd_trivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:57:14.342564+00:00
-- url     : https://prove2.me/theorems/d6b7e467-eaaf-5892-a133-126c986b0d78
-- title:
--   QB: col Add trivial
-- statement:
--   The QB construction uses the col Add trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L182-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L182-L205

import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K]

theorem Formalism.MainNotions.flipOneThree.Pf.QB.colAdd_trivial {k : ℕ} (l j : Fin k) (c : K) (f : MvPolynomial (Fin k × Fin k) K)
    (hf : ∀ m, coeff m f ≠ 0 → Finsupp.weight (colW k k) m j = 0) : colAdd K l j c f = f := by sorry
