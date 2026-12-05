-- Prove2me | Theorems.hex_9a.hex_1e.Thm_GlobalTheory_CompanionTheory_GE_killed_restrictSys
-- name    : GlobalTheory.CompanionTheory.GE.killed_restrictSys
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:58:33.711411+00:00
-- url     : https://prove2.me/theorems/9a1ecb41-684a-58e2-bf2a-5ee35db7613e
-- title:
--   GE: killed restrict Sys
-- statement:
--   The GE construction uses the killed restrict Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedSystemKilledByIdeal.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedSystemKilledByIdeal.lean#L8-L24

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSectionsStatement
import Definitions.hex_d7.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedSystemKilledByIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.killed_restrictSys {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] {E : X.Modules} (J : X.IdealSheafData)
    (D : Subobject E) (S : ℕ → Subobject E) (c : ℕ)
    (h : ∀ (n : ℕ) (U : X.affineOpens) (a : Γ(X, U)), a ∈ J.ideal U →
      ∀ x ∈ secs D U, a • x ∈ secs (S n) U) (e : ℕ) :
    Killed J (restrictSys I D S c e) := by sorry
