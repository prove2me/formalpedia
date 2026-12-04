-- Prove2me | Theorems.hex_4e.hex_6c.Thm_UpperTheory_TP_RP_Der_hasSum_cauchy
-- name    : UpperTheory.TP.RP.Der.hasSum_cauchy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:08.269494+00:00
-- url     : https://prove2.me/theorems/4e6cb147-d65a-58bc-bac0-2a0d79ddb176
-- title:
--   Der: has Sum cauchy
-- statement:
--   The Der construction uses the has Sum cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L11-L18

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_70.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealLift
noncomputable section
open UpperTheory UpperTheory.TP UpperTheory.TP.RP UpperTheory.TP.RP.Der
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem UpperTheory.TP.RP.Der.hasSum_cauchy {a b : ℕ → ℂ} {A B : ℂ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * b p.2) (A * B) := by sorry
