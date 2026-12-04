-- Prove2me | Theorems.hex_7b.hex_9f.Thm_UpperTheory_TP_RP_Der_pow_mem
-- name    : UpperTheory.TP.RP.Der.pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:10.156084+00:00
-- url     : https://prove2.me/theorems/7b9f307b-1d13-58cd-a8f7-3f45c84f5734
-- title:
--   Der: pow mem
-- statement:
--   The Der construction uses the pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L54-L58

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

theorem UpperTheory.TP.RP.Der.pow_mem {D : Derivation ℂ R R} {P : R} {N : Submodule ℂ R} (hP : P ∈ N) (hN : ∀ y ∈ N, D y ∈ N) (n : ℕ) :
    (D.toLinearMap ^ n) P ∈ N := by sorry
