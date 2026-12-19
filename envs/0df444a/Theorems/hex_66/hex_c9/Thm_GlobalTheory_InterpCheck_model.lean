-- Prove2me | Theorems.hex_66.hex_c9.Thm_GlobalTheory_InterpCheck_model
-- name    : GlobalTheory.InterpCheck.model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:50.574405+00:00
-- url     : https://prove2.me/theorems/66c9d6d6-6477-5628-881e-92bac799616c
-- title:
--   Interp Check: model
-- statement:
--   The Interp Check construction uses the model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/SumPnormMonAll.lean#L446-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/SumPnormMonAll.lean#L446-L462

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_e4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLtMulOfLt
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiInterpInterpC
import Definitions.hex_99.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumBoundedBelow
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_e1.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradStatementPfB
import Definitions.hex_ce.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_EtaStatementHolds
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ComplexConjugate Matrix
open GlobalTheory GlobalTheory.InterpCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open GlobalTheory.TwoLines Lines

theorem GlobalTheory.InterpCheck.model (h : Module.finrank ℚ E = 4) :
    ∃ (X : Data E 2) (Xa : ArchInM X) (Fl : FlatM X Xa), Fl.δ = 2 ∧ PropDisc X ∧ Margin X Xa ∧ MarginC X Xa ∧
      (∃ C : ℝ, ∀ x ∈ X.dom, Xa.ps0 x ≤ C) ∧ (∀ P, X.IsBddSec Xa.Fp P → P ∈ X.SS Xa.Fp) ∧
      ModeHalfStatement X ∧
      ∃ F ∈ X.SSgt Xa.Fp Xa.c1, ∃ j j', F (Fl.xs j) = 1 ∧ F (Fl.xs j') = 0 := by sorry
