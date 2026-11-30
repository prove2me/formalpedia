-- Prove2me | Theorems.hex_d3.hex_67.Thm_GlobalTheory_SphJet_Taylor_analyticAt_expC
-- name    : GlobalTheory.SphJet.Taylor.analyticAt_expC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:49.402435+00:00
-- url     : https://prove2.me/theorems/d367046b-bcb5-5451-8242-b48e272ca72f
-- title:
--   Taylor: analytic At exp C
-- statement:
--   The Taylor construction uses the analytic At exp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IteratedDerivInnerExpEqWordJetForms.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IteratedDerivInnerExpEqWordJetForms.lean#L30-L32

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_18.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.Taylor
variable {n : ℕ}

theorem GlobalTheory.SphJet.Taylor.analyticAt_expC (Z : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => NormedSpace.exp (t • Z)) s := by sorry
