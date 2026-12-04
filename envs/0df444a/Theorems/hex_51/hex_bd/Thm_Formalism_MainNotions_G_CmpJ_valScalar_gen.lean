-- Prove2me | Theorems.hex_51.hex_bd.Thm_Formalism_MainNotions_G_CmpJ_valScalar_gen
-- name    : Formalism.MainNotions.G.CmpJ.valScalar_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:44:00.17233+00:00
-- url     : https://prove2.me/theorems/51bdd845-9b2b-5353-8ca4-939d5a2cbfda
-- title:
--   Cmp J: val Scalar gen
-- statement:
--   The Cmp J construction uses the val Scalar gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L76-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L76-L144

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]

theorem Formalism.MainNotions.G.CmpJ.valScalar_gen (hinj : Function.Injective (algebraMap O Kf)) (e : LL →+* Kf) (val : AddValuation LL (WithTop ℤ))
    (hint : ∀ x, (0 : WithTop ℤ) ≤ val x ↔ e x ∈ Set.range (algebraMap O Kf)) (p E : ℕ) (hE : 0 < E)
    (hp : val (p : LL) = (((E : ℕ) : ℤ) : WithTop ℤ)) (a : LL) (n : ℤ) (han : val a = (n : WithTop ℤ)) (s : ℝ) (ϖ : O)
    (hϖ : Irreducible ϖ) (o : O)
    (ho : e a = algebraMap O Kf ϖ ^ ⌈s * ((addVal O (p : O)).toNat : ℝ)⌉ * algebraMap O Kf o) : (E : ℝ) * s ≤ (n : ℝ) := by sorry
