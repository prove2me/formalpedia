-- Prove2me | Theorems.hex_a3.hex_c1.Thm_GlobalTheory_InterpCheck_leviRh_definite
-- name    : GlobalTheory.InterpCheck.leviRh_definite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:09.861753+00:00
-- url     : https://prove2.me/theorems/a3c12a7c-c8b8-5f22-930f-171425178b9c
-- title:
--   Interp Check: levi Rh definite
-- statement:
--   The Interp Check construction uses the levi Rh definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/SumPnormMonAll.lean#L395-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/SumPnormMonAll.lean#L395-L407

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

theorem GlobalTheory.InterpCheck.leviRh_definite (X : Data E r) (hp : X.p0 = 0 ∨ X.p0 = r) (x0 : Frame X.Ψ r) (ho : IsOrth X x0)
    (z : V (nd X)) (ξ : Fin (nd X) → ℂ) : leviRh X x0 z ξ = 0 := by sorry
