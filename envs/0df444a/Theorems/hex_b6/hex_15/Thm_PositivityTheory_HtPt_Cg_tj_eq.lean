-- Prove2me | Theorems.hex_b6.hex_15.Thm_PositivityTheory_HtPt_Cg_tj_eq
-- name    : PositivityTheory.HtPt.Cg.tj_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:46.814439+00:00
-- url     : https://prove2.me/theorems/b615d147-461e-5791-ade4-1445e3243de3
-- title:
--   Cg: tj eq
-- statement:
--   The Cg construction uses the tj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L124-L126

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_fc.hex_75.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_JetOfMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open IsLocalRing
variable {k : Type} [Field k] {Z : Scheme.{0}} {π : Z ⟶ Sp k} {κ : Type}

theorem PositivityTheory.HtPt.Cg.tj_eq [Fintype κ] [DecidableEq κ] (m : ℕ) (F : MvPowerSeries κ k) :
    GlobalTheory.JetExpansion.tj m F = psJet m F := by sorry
