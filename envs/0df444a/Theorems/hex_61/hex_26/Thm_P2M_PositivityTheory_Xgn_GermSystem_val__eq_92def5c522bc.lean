-- Prove2me | Theorems.hex_61.hex_26.Thm_P2M_PositivityTheory_Xgn_GermSystem_val__eq_92def5c522bc
-- name    : P2M_PositivityTheory_Xgn_GermSystem_val__eq_92def5c522bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:55.031154+00:00
-- url     : https://prove2.me/theorems/6126cbfa-1745-43a3-9933-f5dee795d878
-- title:
--   P2 M Positivity Theory Xgn Germ System val  eq 92def5c522bc: P2 M Positivity Theory Xgn Germ System val  eq 92def5c522bc
-- statement:
--   The P2 M Positivity Theory Xgn Germ System val  eq 92def5c522bc construction uses the P2 M Positivity Theory Xgn Germ System val  eq 92def5c522bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ActGeneratorZero.lean#L190-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ActGeneratorZero.lean#L190-L197

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d n : ℕ}
variable (g g₂ : GermAt t x d)
variable {g g₂} {φ : Q S d 1} (hφ : ∀ m, g₂.x m = PP m g.x φ)
include hφ
omit hφ

theorem P2M_PositivityTheory_Xgn_GermSystem_val__eq_92def5c522bc (hp : PowFns t) {K : Type} [Fintype K] {ξ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
    {w w' : LB.Gen (LB.LinComb t.PP.L ξ ε)} (hw : w.IsGen) (hw' : w'.IsGen) {T : Over X0} {z : T.left} {J}
    (hJ : Good t.PP.L z J) (h : val₂ w z J (1 : T ⟶ t.G) 1 = 1) (h' : val₂ w' z J (1 : T ⟶ t.G) 1 = 1)
    (p q : T ⟶ t.G) : val₂ w z J p q = val₂ w' z J p q := by sorry

alias «PositivityTheory».«Xgn».«GermSystem».«val₂_eq» := P2M_PositivityTheory_Xgn_GermSystem_val__eq_92def5c522bc
