-- Prove2me | Theorems.hex_57.hex_50.Thm_GlobalTheory_RootsSplitTest_zCard_pos
-- name    : GlobalTheory.RootsSplitTest.zCard_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:43:35.899748+00:00
-- url     : https://prove2.me/theorems/57505592-87f9-5eb7-979b-064fc20e0ee1
-- title:
--   Roots Split Test: z Card pos
-- statement:
--   The Roots Split Test construction uses the z Card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PowSqEqOneOfKilledBy.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PowSqEqOneOfKilledBy.lean#L22-L26

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SplittingOfRoots
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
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
open GlobalTheory GlobalTheory.RootsSplitTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.SplittingOfRoots
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)

theorem GlobalTheory.RootsSplitTest.zCard_pos (Dw : Datum H) {n : ℕ} (Λ : GenLat E n) (N M : ℕ) (hU : Λ.Unimod) (hL : Λ.LevOK N M) :
    0 < Λ.zCard N (Dw.p + Dw.q) := by sorry
