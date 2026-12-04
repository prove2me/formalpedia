-- Prove2me | Theorems.hex_bc.hex_eb.Thm_UpperTheory_TP_RP_linDer_apply
-- name    : UpperTheory.TP.RP.linDer_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:56.881471+00:00
-- url     : https://prove2.me/theorems/bcebb6f2-0a57-51f8-8b4c-62e7eb3f4956
-- title:
--   RP: lin Der apply
-- statement:
--   The RP construction uses the lin Der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L147-L149

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem UpperTheory.TP.RP.linDer_apply (T : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) :
    linDer T f = ∑ l, ∑ l', T l l' • (X l * pderiv l' f) := by sorry
