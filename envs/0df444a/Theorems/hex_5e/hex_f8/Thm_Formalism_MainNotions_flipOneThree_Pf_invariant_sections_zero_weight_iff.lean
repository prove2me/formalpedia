-- Prove2me | Theorems.hex_5e.hex_f8.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_zero_weight_iff
-- name    : Formalism.MainNotions.flipOneThree.Pf.invariant_sections_zero_weight_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:36.562106+00:00
-- url     : https://prove2.me/theorems/5ef8b7d1-48a1-5385-8f1c-1810e4ee4b20
-- title:
--   Pf: invariant sections zero weight iff
-- statement:
--   The Pf construction uses the invariant sections zero weight iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L55-L74

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.invariant_sections_zero_weight_iff {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (Λ : Submodule O (Fin (m + 1) → Kf))
    (hΛ : IsLattice O Λ) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    F ∈ H0 O m 0 Λ ↔ ∃ c : O, F = C (algebraMap O Kf c) := by sorry
