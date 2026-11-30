-- Prove2me | Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
-- name    : GlobalTheory.DualPairCheck.trace_cA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:35.378395+00:00
-- url     : https://prove2.me/theorems/ce5d3781-5eb7-444b-95ba-a1f088f95b55
-- title:
--   Dual Pair Check: trace c A
-- statement:
--   The Dual Pair Check construction uses the trace c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L117-L123

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DualPairCheck.trace_cA (x : Formalism.L2.Theta.AE D) :
    Algebra.trace (AF D.host.F) (Formalism.L2.Theta.AE D) (cA D x) = Algebra.trace (AF D.host.F) (Formalism.L2.Theta.AE D) x := by sorry
