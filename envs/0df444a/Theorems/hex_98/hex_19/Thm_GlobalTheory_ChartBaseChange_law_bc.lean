-- Prove2me | Theorems.hex_98.hex_19.Thm_GlobalTheory_ChartBaseChange_law_bc
-- name    : GlobalTheory.ChartBaseChange.law_bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:30.131624+00:00
-- url     : https://prove2.me/theorems/9819fb71-5418-53ac-afc3-4be6e0a9446b
-- title:
--   Chart Base Change: law bc
-- statement:
--   The Chart Base Change construction uses the law bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupJetsChart.lean#L240-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupJetsChart.lean#L240-L265

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
variable (φ : V →+* V') (G : Over (Sp V)) [GrpObj G] (G' : Over (Sp V')) [GrpObj G'] (Fm : G'.left ⟶ G.left)
  (hP : IsGrpPullback G' G (spMap φ) Fm)
variable {d : ℕ} (z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)) (z' : GlobalTheory.PowGerm.JetPts G' (Fin 1 × Fin d))
  (hz : ∀ m, (z' m).left ≫ Fm = spMap (jetCoef φ (Fin 1 × Fin d) m) ≫ (z m).left)
include hP hz

theorem GlobalTheory.ChartBaseChange.law_bc (m : ℕ) (F : Fin d → PS V 2 d) (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (F' : Fin d → PS V' 2 d) (hF' : ∀ j, MvPowerSeries.constantCoeff (F' j) = 0)
    (e : ∀ j, F' j = MvPowerSeries.map φ (F j))
    (hl : Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m =
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (0 : Fin 2)) ≫ z m) *
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (1 : Fin 2)) ≫ z m)) :
    algOverHom (substJ m F' hF') ≫ toAlg (z' m) =
      (algOverHom (jetPt (d := d) (0 : Fin 2) m) ≫ toAlg (z' m)) *
        (algOverHom (jetPt (d := d) (1 : Fin 2) m) ≫ toAlg (z' m)) := by sorry
