-- Prove2me | Theorems.hex_63.hex_5c.Thm_GlobalTheory_CompanionTheory_InertZeta_levi_mul_last
-- name    : GlobalTheory.CompanionTheory.InertZeta.levi_mul_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:06:06.456155+00:00
-- url     : https://prove2.me/theorems/635cb68a-d545-4267-8696-8c371d35e5ae
-- title:
--   Inert Zeta: levi mul last
-- statement:
--   The Inert Zeta construction uses the levi mul last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CosetInjective.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CosetInjective.lean#L43-L49

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_49.hex_53.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertZeta.levi_mul_last {x y : GU σ (N + 2)} (hx : x ∈ leviU σ (blk N)) :
    mat (x * y) (Fin.last (N + 1)) (Fin.last (N + 1)) =
      mat x (Fin.last (N + 1)) (Fin.last (N + 1)) * mat y (Fin.last (N + 1)) (Fin.last (N + 1)) := by sorry
