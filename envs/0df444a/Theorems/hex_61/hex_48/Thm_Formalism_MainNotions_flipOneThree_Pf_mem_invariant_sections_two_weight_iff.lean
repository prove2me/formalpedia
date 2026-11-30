-- Prove2me | Theorems.hex_61.hex_48.Thm_Formalism_MainNotions_flipOneThree_Pf_mem_invariant_sections_two_weight_iff
-- name    : Formalism.MainNotions.flipOneThree.Pf.mem_invariant_sections_two_weight_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:01:27.493314+00:00
-- url     : https://prove2.me/theorems/6148619a-d2c3-566a-afce-72699224c0eb
-- title:
--   Pf: mem invariant sections two weight iff
-- statement:
--   The Pf construction uses the mem invariant sections two weight iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L42-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsTwoWeightIff.lean#L42-L74

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_cb.hex_06.Def_Formalism_PolynomialDimension_FinalHar
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.mem_invariant_sections_two_weight_iff (hCO : CartanOnto) {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] [IsFractionRing O Kf] (m a b : ℕ) (hm : 1 ≤ m) (Λ : Submodule O (Fin (m + 1) → Kf))
    (hΛ : IsLattice O Λ) (y : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    y ∈ H0 O m (wtPQ m a b) Λ ↔ ∃ x ∈ twoLat O m a b Λ, deltaB Kf m x = y := by sorry
