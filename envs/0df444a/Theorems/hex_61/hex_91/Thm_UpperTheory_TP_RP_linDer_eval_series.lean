-- Prove2me | Theorems.hex_61.hex_91.Thm_UpperTheory_TP_RP_linDer_eval_series
-- name    : UpperTheory.TP.RP.linDer_eval_series
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:27.869407+00:00
-- url     : https://prove2.me/theorems/61911933-5d2f-5a3b-8fb0-5cbf3ece1129
-- title:
--   RP: lin Der eval series
-- statement:
--   The RP construction uses the lin Der eval series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L218-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L218-L252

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

theorem UpperTheory.TP.RP.linDer_eval_series (T G : Matrix σ σ ℂ)
    (hG : ∀ i j, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * (T ^ n) i j) (G i j)) (z : σ → ℂ)
    (P : MvPolynomial σ ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      eval z ((((linDer T : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) :
        MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ n) P)) (eval z (linSub G P)) := by sorry
