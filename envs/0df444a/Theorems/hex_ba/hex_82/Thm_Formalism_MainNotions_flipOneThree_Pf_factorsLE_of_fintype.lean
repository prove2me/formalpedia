-- Prove2me | Theorems.hex_ba.hex_82.Thm_Formalism_MainNotions_flipOneThree_Pf_factorsLE_of_fintype
-- name    : Formalism.MainNotions.flipOneThree.Pf.factorsLE_of_fintype
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:20.082069+00:00
-- url     : https://prove2.me/theorems/ba82c4d2-7a8f-5504-ba02-8163f8505884
-- title:
--   Pf: factors LE of fintype
-- statement:
--   The Pf construction uses the factors LE of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L82-L92

import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Definitions.hex_76.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NLeDAll
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.factorsLE_of_fintype {O Kf V V' : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] [AddCommGroup V] [Module O V] [AddCommGroup V'] [Module O V'] (p : ℕ) (be : V → V' → Kf)
    (A : Submodule O V) (A' : Submodule O V') {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → V) (y : ι → V')
    (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A') (z : O) (hz : z ≠ 0) {D : ℝ} (hv : vLEO p z D)
    (h : ∀ i j, be (x i) (y j) = if i = j then algebraMap O Kf z else 0) :
    FactorsLE p be A A' (Fintype.card ι) D := by sorry
