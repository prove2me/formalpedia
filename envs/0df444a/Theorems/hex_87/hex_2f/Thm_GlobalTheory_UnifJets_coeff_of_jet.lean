-- Prove2me | Theorems.hex_87.hex_2f.Thm_GlobalTheory_UnifJets_coeff_of_jet
-- name    : GlobalTheory.UnifJets.coeff_of_jet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:39.36746+00:00
-- url     : https://prove2.me/theorems/872fa09e-7542-5513-b4d8-85c7a3c259e4
-- title:
--   Unif Jets: coeff of jet
-- statement:
--   The Unif Jets construction uses the coeff of jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPowFrame.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPowFrame.lean#L77-L85

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermExistsUniqueLinearBis
import Definitions.hex_2d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalJetsReindexFinStatement
import Definitions.hex_26.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.UnifJets

theorem GlobalTheory.UnifJets.coeff_of_jet {V F κ : Type} [CommRing V] [CommRing F] [Fintype κ] [DecidableEq κ] (φ : V →+* F) (m : ℕ)
    (f : MvPowerSeries κ V) (g : MvPowerSeries κ F) (c : F)
    (h : psJet m g = algebraMap F _ c * jetCoef φ κ m (psJet m f)) (e : κ →₀ ℕ) (he : e.degree ≤ m) :
    MvPowerSeries.coeff e g = c * φ (MvPowerSeries.coeff e f) := by sorry
