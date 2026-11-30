-- Prove2me | Theorems.hex_b0.hex_22.Thm_GlobalTheory_OverMove_gw_triangle
-- name    : GlobalTheory.OverMove.gw_triangle
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:10:32.605146+00:00
-- url     : https://prove2.me/theorems/b022e89a-669f-571e-9263-a50ab98ad363
-- title:
--   Over Move: gw triangle
-- statement:
--   The Over Move construction uses the gw triangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L105-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L105-L134

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S₂ T : Scheme.{0}}

theorem GlobalTheory.OverMove.gw_triangle {t : SAB H S} {t₂ : SAB H S₂} {u : SAB H T} {r r' : S₂ ⟶ S} {ρ : S₂ ⟶ S₂} {x : T ⟶ S₂}
    (hu : Function.Surjective u.G.hom.appTop.hom)
    (m : SABMap t₂ t r) (m' : SABMap t₂ t r') (ν : SABMap t₂ t₂ ρ) (n : SABMap u t₂ x)
    (hφ : n.φ ≫ m.φ = (n.φ ≫ ν.φ) ≫ m'.φ) (hx : x ≫ r = (x ≫ ρ) ≫ r')
    {w₀ : LB.Iso t₂.PP.L (t.PP.L.pull m.φ)} {w₀' : LB.Iso t₂.PP.L (t.PP.L.pull m'.φ)}
    {w : LB.Iso t₂.PP.L (t₂.PP.L.pull ν.φ)} (h₀ : RigIso m w₀) (h₀' : RigIso m' w₀') (h : RigIso ν w)
    {Z : Scheme.{0}} (f : Z ⟶ u.G.left) (z : Z) (j : t.PP.L.ι) (i' i : t₂.PP.L.ι)
    (hj : m.φ (n.φ (f z)) ∈ t.PP.L.U j) (hi' : ν.φ (n.φ (f z)) ∈ t₂.PP.L.U i') (hi : n.φ (f z) ∈ t₂.PP.L.U i) :
    gw w₀ (f ≫ n.φ) z j i = gw w₀' ((f ≫ n.φ) ≫ ν.φ) z j i' * gw w (f ≫ n.φ) z i' i := by sorry
