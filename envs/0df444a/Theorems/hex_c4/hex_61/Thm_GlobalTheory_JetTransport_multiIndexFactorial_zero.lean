-- Prove2me | Theorems.hex_c4.hex_61.Thm_GlobalTheory_JetTransport_multiIndexFactorial_zero
-- name    : GlobalTheory.JetTransport.multiIndexFactorial_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:12:38.12121+00:00
-- url     : https://prove2.me/theorems/c4614855-30e9-5b48-a0fa-770bdd1b86a2
-- title:
--   Jet Transport: multi Index Factorial zero
-- statement:
--   The Jet Transport construction uses the multi Index Factorial zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L15-L15

import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
noncomputable section
open GlobalTheory GlobalTheory.JetTransport
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.JetTransport.multiIndexFactorial_zero : (factP (0 : σ →₀ ℕ) : ℂ_[p]) = 1 := by sorry
