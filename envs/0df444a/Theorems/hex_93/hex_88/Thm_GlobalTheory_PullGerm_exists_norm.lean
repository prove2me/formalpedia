-- Prove2me | Theorems.hex_93.hex_88.Thm_GlobalTheory_PullGerm_exists_norm
-- name    : GlobalTheory.PullGerm.exists_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:11:12.889634+00:00
-- url     : https://prove2.me/theorems/9388351e-de40-583e-8d16-934e5c00785e
-- title:
--   Pull Germ: exists norm
-- statement:
--   The Pull Germ construction uses the exists norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L36-L62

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

theorem GlobalTheory.PullGerm.exists_norm {S : Scheme.{0}} {G : Over S} [GrpObj G] (Lr : RigLB G) (f : G ⟶ G) [IsMonHom f] {N : ℕ}
    (hN : 1 ≤ N) (mu : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1])) (hmu : mu.IsGen) :
    ∃ mu' : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1]), mu'.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ S) (z : Z) (J), Good Lr.L z J →
        val mu' (r ≫ eSec G) z J = val (GeneratorPullback.powGen Lr.L _ _ Lr.rig (N - 1)) r z J := by sorry
