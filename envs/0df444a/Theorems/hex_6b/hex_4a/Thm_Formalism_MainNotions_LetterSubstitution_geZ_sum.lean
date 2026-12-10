-- Prove2me | Theorems.hex_6b.hex_4a.Thm_Formalism_MainNotions_LetterSubstitution_geZ_sum
-- name    : Formalism.MainNotions.LetterSubstitution.geZ_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:31:16.974852+00:00
-- url     : https://prove2.me/theorems/6b4a6589-9045-5b4a-90ed-b67b66ea58ca
-- title:
--   Letter Substitution: ge Z sum
-- statement:
--   The Letter Substitution construction uses the ge Z sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/GeZSum.lean#L51-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/GeZSum.lean#L51-L87

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks

theorem Formalism.MainNotions.LetterSubstitution.geZ_sum {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) {κ : Type*}
    (s : Finset κ) (f : κ → MvPolynomial (ι × Fin n) R) (t : ℝ)
    (h : ∀ i ∈ s, geZ (valS LL S (f i)) t) : geZ (valS LL S (∑ i ∈ s, f i)) t := by sorry
