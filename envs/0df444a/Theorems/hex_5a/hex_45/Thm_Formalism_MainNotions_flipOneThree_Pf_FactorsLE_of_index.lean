-- Prove2me | Theorems.hex_5a.hex_45.Thm_Formalism_MainNotions_flipOneThree_Pf_FactorsLE_of_index
-- name    : Formalism.MainNotions.flipOneThree.Pf.FactorsLE_of_index
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:24:45.979129+00:00
-- url     : https://prove2.me/theorems/5a45554a-f8a6-5641-998f-37ef4bbbb661
-- title:
--   Pf: Factors LE of index
-- statement:
--   The Pf construction uses the Factors LE of index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L106-L119

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.FactorsLE_of_index {O Kf V V' : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] [AddCommGroup V] [Module O V] [AddCommGroup V'] [Module O V'] {p : ℕ} {be : V → V' → Kf}
    {A : Submodule O V} {A' : Submodule O V'} {D : ℝ} {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ)
    (hcard : Fintype.card I = n) (x : I → V) (y : I → V') (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A') (z : O)
    (M : Matrix I I O) (hz : z ≠ 0) (hv : vLEO p z D)
    (hM : ∀ i j, ∑ l, be (x i) (y l) * algebraMap O Kf (M l j) = if i = j then algebraMap O Kf z else 0) :
    FactorsLE p be A A' n D := by sorry
