-- Prove2me | Theorems.hex_90.hex_31.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_val__one_a756b7d774ac
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_val__one_a756b7d774ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:56:34.084251+00:00
-- url     : https://prove2.me/theorems/9031a333-adfc-5727-a072-9a539c90af3c
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR val  one a756b7d774ac: P2 M Reciprocity Theory Chart Restriction G DVR val  one a756b7d774ac
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR val  one a756b7d774ac construction uses the P2 M Reciprocity Theory Chart Restriction G DVR val  one a756b7d774ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L59-L65

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left}

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_val__one_a756b7d774ac {K : Type} [Fintype K] {φ : K → ((A ⊗ A).left ⟶ A.left)} {ε : K → ℤ} {u : LB.Gen (LB.LinComb L φ ε)}
    (h₀ : LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ u (zero2 A)) (LB.oneGen L)) {y : (𝟙_ (Over S)).left} {J}
    (hJ : Good L y J) : val₂ u y J (1 : 𝟙_ (Over S) ⟶ A) 1 = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«val₂_one» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_val__one_a756b7d774ac
