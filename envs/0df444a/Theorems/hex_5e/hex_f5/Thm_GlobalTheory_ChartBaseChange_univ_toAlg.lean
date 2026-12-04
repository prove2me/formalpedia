-- Prove2me | Theorems.hex_5e.hex_f5.Thm_GlobalTheory_ChartBaseChange_univ_toAlg
-- name    : GlobalTheory.ChartBaseChange.univ_toAlg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:29.977483+00:00
-- url     : https://prove2.me/theorems/5ef581c6-df09-508e-99a9-6d933612c884
-- title:
--   Chart Base Change: univ to Alg
-- statement:
--   The Chart Base Change construction uses the univ to Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupJetsChart.lean#L181-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupJetsChart.lean#L181-L215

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

theorem GlobalTheory.ChartBaseChange.univ_toAlg (G : Over (Sp V)) [GrpObj G] (κ : Type) (z : GlobalTheory.PowGerm.JetPts G κ)
    (hz : GlobalTheory.PowGerm.IsUnivJ G κ z) :
    (∀ m, algOverHom (jetTruncR V κ m) ≫ toAlg (z (m + 1)) = toAlg (z m)) ∧
    (∀ m, algOverHom (jetZeroR V κ m) ≫ toAlg (z m) = toUnit _ ≫ η[G]) ∧
    ∀ (κ' : Type) (m : ℕ) (y : algOver V (JetR V κ' m) ⟶ G),
      algOverHom (jetZeroR V κ' m) ≫ y = toUnit _ ≫ η[G] →
      ∃! ψ : JetR V κ m →ₐ[V] JetR V κ' m,
        (∀ j, jetZeroR V κ' m (ψ (zR m j)) = 0) ∧ y = algOverHom ψ ≫ toAlg (z m) := by sorry
