-- Prove2me | Theorems.hex_4e.hex_e2.Thm_GlobalTheory_PullGerm_series_pull
-- name    : GlobalTheory.PullGerm.series_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:07:05.443775+00:00
-- url     : https://prove2.me/theorems/4ee29698-56a6-5c5e-971a-f9851b945a35
-- title:
--   Pull Germ: series pull
-- statement:
--   The Pull Germ construction uses the series pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L169-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L169-L214

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
open GlobalTheory.JetSer GlobalTheory.JetSer.FBOf ReciprocityTheory.ChartRestriction.G.Chart
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {d : ℕ}

theorem GlobalTheory.PullGerm.series_pull (hJet : JetAlgSt) (hRep : RepSt) {x : JetSer.Fam G (Fin d)} (hx : IsUnivChart G d x)
    {L : LB G.left} (hL : L.IsLB) (j : L.ι) {f : G ⟶ G} {α : Pt R 1 d} (hα : IsMapOf x x f α) {N k q : ℕ}
    (mu : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1]))
    (σ : H0 L k) (σ' : H0 L q) (t : R)
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J →
      sval σ' r z J = constVal (r ≫ G.hom) z t * (sval σ (r ≫ f.left) z J * (val mu r z J).val ^ k))
    {M S S' : PS R 1 d} (hM : IsSer1 x _ (mu.s (fun _ => j)).val M) (hS : IsSer1 x _ (σ.f (fun _ => j)) S)
    (hS' : IsSer1 x _ (σ'.f (fun _ => j)) S') :
    S' = MvPowerSeries.C t * (ev (n := 1) ![α] S * M ^ k) := by sorry
