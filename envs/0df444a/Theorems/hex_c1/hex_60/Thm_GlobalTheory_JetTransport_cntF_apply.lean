-- Prove2me | Theorems.hex_c1.hex_60.Thm_GlobalTheory_JetTransport_cntF_apply
-- name    : GlobalTheory.JetTransport.cntF_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:12:33.495554+00:00
-- url     : https://prove2.me/theorems/c160e3ad-9f07-5fef-9989-c92740948aa9
-- title:
--   Jet Transport: cnt F apply
-- statement:
--   The Jet Transport construction uses the cnt F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean#L104-L109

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
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.JetTransport.cntF_apply {m : ℕ} (f : Fin m → σ) (i : σ) : cntF f i = cnt f i := by sorry
