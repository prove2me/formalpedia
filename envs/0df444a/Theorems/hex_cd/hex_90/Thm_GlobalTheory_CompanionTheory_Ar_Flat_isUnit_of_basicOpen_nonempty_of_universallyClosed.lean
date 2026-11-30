-- Prove2me | Theorems.hex_cd.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isUnit_of_basicOpen_nonempty_of_universallyClosed
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.isUnit_of_basicOpen_nonempty_of_universallyClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:42.713164+00:00
-- url     : https://prove2.me/theorems/cd90e31b-e7c9-4021-b9b7-e887cd0319a3
-- title:
--   Flat: is Unit of basic Open nonempty of universally Closed
-- statement:
--   The Flat construction uses the is Unit of basic Open nonempty of universally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L62-L73

import Mathlib
import Definitions.hex_de.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitOfBasicOpenNonemptyOfUniversallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.isUnit_of_basicOpen_nonempty_of_universallyClosed :
    ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
      [UniversallyClosed f] [ConnectedSpace X] (a : Γ(X, ⊤)),
      ((X.basicOpen a : X.Opens) : Set X).Nonempty → IsUnit a := by sorry
