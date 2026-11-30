-- Prove2me | Theorems.hex_65.hex_94.Thm_GlobalTheory_PlaceFormPt_coord_comp
-- name    : GlobalTheory.PlaceFormPt.coord_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:11:31.223141+00:00
-- url     : https://prove2.me/theorems/65940baa-a3ce-51d2-b37b-33005ede9208
-- title:
--   Place Form Pt: coord comp
-- statement:
--   The Place Form Pt construction uses the coord comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L264-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L264-L281

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {d : ℕ}
omit [GrpObj G]

theorem GlobalTheory.PlaceFormPt.coord_comp {z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)} (g : G ⟶ G) (F : Fin d → PS V 1 d)
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (law : ∀ m, z m ≫ g =
      Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m)
    (χ : PS V 1 d →ₐ[V] V) (hχ : ∀ i, χ (MvPowerSeries.X i) ∈ maximalIdeal V) {α δ : Fin d → V}
    (h0 : ∀ p : Fin 1 × Fin d, α p.2 = χ (MvPowerSeries.X p))
    (hδ : Small δ) (e : ∀ j, δ j = χ (F j)) (a : Sp V ⟶ G.left) (h : Coord z a fun p => α p.2) :
    Coord z (a ≫ g.left) fun p => δ p.2 := by sorry
