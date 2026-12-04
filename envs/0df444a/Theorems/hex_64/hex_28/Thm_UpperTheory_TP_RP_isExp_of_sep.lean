-- Prove2me | Theorems.hex_64.hex_28.Thm_UpperTheory_TP_RP_isExp_of_sep
-- name    : UpperTheory.TP.RP.isExp_of_sep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:10.511495+00:00
-- url     : https://prove2.me/theorems/6428ff92-f70d-5f5c-81ca-a8e07af1bc15
-- title:
--   RP: is Exp of sep
-- statement:
--   The RP construction uses the is Exp of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L70-L90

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

theorem UpperTheory.TP.RP.isExp_of_sep {V : Type} [AddCommGroup V] [Module ℂ V] {L U : Module.End ℂ V} (hL : LocFin L)
    (E : Set (V →ₗ[ℂ] ℂ)) (hE : ∀ v, (∀ e ∈ E, e v = 0) → v = 0)
    (h : ∀ e ∈ E, ∀ v, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * e ((L ^ n) v)) (e (U v))) : IsExp L U := by sorry
