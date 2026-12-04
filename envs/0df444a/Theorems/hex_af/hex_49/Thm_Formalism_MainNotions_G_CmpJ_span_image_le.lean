-- Prove2me | Theorems.hex_af.hex_49.Thm_Formalism_MainNotions_G_CmpJ_span_image_le
-- name    : Formalism.MainNotions.G.CmpJ.span_image_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:49:20.825906+00:00
-- url     : https://prove2.me/theorems/af492a1c-0131-53ff-9033-230746a4f64f
-- title:
--   Cmp J: span image le
-- statement:
--   The Cmp J construction uses the span image le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L271-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L271-L290

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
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
open Formalism.L2.G.Cmp
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}

theorem Formalism.MainNotions.G.CmpJ.span_image_le (f : V →ₛₗ[e] W) (A : Subring LL) (hA : ∀ a ∈ A, e a ∈ Set.range (algebraMap O Kf))
    (b : ι → V) (S : Set V) (hS : S ⊆ Submodule.span A (Set.range b)) :
    Submodule.span O (f '' S) ≤ Submodule.span O (Set.range fun i => f (b i)) := by sorry
