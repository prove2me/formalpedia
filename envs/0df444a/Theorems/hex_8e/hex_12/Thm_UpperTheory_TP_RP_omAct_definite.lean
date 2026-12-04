-- Prove2me | Theorems.hex_8e.hex_12.Thm_UpperTheory_TP_RP_omAct_definite
-- name    : UpperTheory.TP.RP.omAct_definite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:29.256725+00:00
-- url     : https://prove2.me/theorems/8e129c7b-d0e0-5e71-99ef-a99442640e22
-- title:
--   RP: om Act definite
-- statement:
--   The RP construction uses the om Act definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L297-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L297-L316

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
open Formalism.BasicNotions.TH

theorem UpperTheory.TP.RP.omAct_definite (n d : ℕ) (T : Matrix (Ln n 0 d 0) (Ln n 0 d 0) ℂ) :
    omAct n 0 d 0 T = ((linDer T : Derivation ℂ (Pol n 0 d 0) (Pol n 0 d 0)) : Pol n 0 d 0 →ₗ[ℂ] Pol n 0 d 0) +
      ((1 / 2 : ℂ) * T.trace) • 1 := by sorry
