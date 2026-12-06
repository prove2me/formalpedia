-- Prove2me | Theorems.hex_d7.hex_90.Thm_GlobalTheory_isBigO_of_vanS
-- name    : GlobalTheory.isBigO_of_vanS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:32.119485+00:00
-- url     : https://prove2.me/theorems/d790e9c9-3acf-5488-97d3-78f44323644e
-- title:
--   Global Theory: is Big O of van S
-- statement:
--   The Global Theory construction uses the is Big O of van S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L75-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/LintegralNormLtTop.lean#L75-L118

import Mathlib
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicBoundOfWeightedL2Statement
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBoundStatement
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralNormLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory

theorem GlobalTheory.isBigO_of_vanS : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (Xa : ArchInM X) (Fl : FlatM X Xa) (a : ℕ) (g : Frame X.Ψ r → ℂ), DifferentiableOn ℂ g X.dom →
    VanS X Fl.xs Fl.s a g →
    ∀ j, (fun z : V (nd X) => g (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ a := by sorry
