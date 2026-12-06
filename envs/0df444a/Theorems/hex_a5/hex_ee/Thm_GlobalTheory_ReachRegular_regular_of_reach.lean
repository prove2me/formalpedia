-- Prove2me | Theorems.hex_a5.hex_ee.Thm_GlobalTheory_ReachRegular_regular_of_reach
-- name    : GlobalTheory.ReachRegular.regular_of_reach
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:37:57.982479+00:00
-- url     : https://prove2.me/theorems/a5ee9e6c-fa19-5bcf-b194-a1cf55c2b5bb
-- title:
--   Reach Regular: regular of reach
-- statement:
--   The Reach Regular construction uses the regular of reach property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ReachedSectionRegularOnIntegralModel.lean#L71-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ReachedSectionRegularOnIntegralModel.lean#L71-L100

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_bd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GeneratorSectionExpansionNuNonnegStatement
import Definitions.hex_b7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackSectionNuNonnegStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTorsionTranslateSectionNuNonnegStatement
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonnegStatement
import Definitions.hex_bb.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAlgClosedValuedFieldOverCompleteDVR
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTwistPullBaseChange
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_50.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PullSec
import Definitions.hex_21.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ReachedSectionRegularOnIntegralModel
import Theorems.hex_fe.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_isPullSec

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
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT exists_isPullSec)
open GlobalTheory GlobalTheory.ReachRegular
set_option maxHeartbeats 1000000

theorem GlobalTheory.ReachRegular.regular_of_reach : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ (k : ℕ) (F : SecN Xo (xOf y) k), Reach Xo (sOf1 y) k F → Regular C k F := by sorry
