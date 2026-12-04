-- Prove2me | Theorems.hex_ca.hex_07.Thm_UpperTheory_TP_RP_eval_series_mul
-- name    : UpperTheory.TP.RP.eval_series_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:57.434269+00:00
-- url     : https://prove2.me/theorems/ca070755-4f34-5c0c-8ba7-dbe04a6ce158
-- title:
--   RP: eval series mul
-- statement:
--   The RP construction uses the eval series mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L118-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L118-L135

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

theorem UpperTheory.TP.RP.eval_series_mul (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (U : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (z : σ → ℂ) {P Q : MvPolynomial σ ℂ}
    (hP : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      eval z (((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ n) P)) (eval z (U P)))
    (hQ : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      eval z (((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ n) Q)) (eval z (U Q))) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      eval z (((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ n) (P * Q))) (eval z (U (P * Q))) := by sorry
