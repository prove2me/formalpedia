-- Prove2me | Theorems.hex_83.hex_7b.Thm_GlobalTheory_BetaAdd_norm_eq
-- name    : GlobalTheory.BetaAdd.norm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:34.963419+00:00
-- url     : https://prove2.me/theorems/837b0020-5f1f-5b83-ae19-7c72483e64fa
-- title:
--   Beta Add: norm eq
-- statement:
--   The Beta Add construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/BetaAtAddLeftAndDiagEqTwoOrder.lean#L133-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/BetaAtAddLeftAndDiagEqTwoOrder.lean#L133-L138

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BetaAdd
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.BetaAdd.norm_eq {C : Type} [NormedField C] (f : R →+* C) (hf : ∀ a, ‖f a‖ ≤ 1) (z : (TK R).left) {x y : R}
    {X Y : ((TK R).left.presheaf.stalk z)ˣ} (hX : toGen z x = X.val) (hY : toGen z y = Y.val)
    (h : QuotientGroup.mk' (intU z) X = QuotientGroup.mk' (intU z) Y) : ‖f x‖ = ‖f y‖ := by sorry
