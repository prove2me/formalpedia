-- Prove2me | Theorems.hex_da.hex_21.Thm_GlobalTheory_T_local_ring_point_finite_descent
-- name    : GlobalTheory.T.local_ring_point_finite_descent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:31:26.163291+00:00
-- url     : https://prove2.me/theorems/da21b729-183a-4477-a1d9-187b62ddfc5e
-- title:
--   T: local ring point finite descent
-- statement:
--   The T construction uses the local ring point finite descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingPointFiniteDescentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingPointFiniteDescentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescent
import Mathlib
import Definitions.hex_69.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_ring_point_finite_descent : ∀ {R : Type} [CommRing R] [Algebra.FiniteType ℤ R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] {T : Type} [CommRing T] [IsLocalRing T] (v : Spec (CommRingCat.of T) ⟶ X), ∃ s : Finset T, ∀ (S : Type) [CommRing S] (φ : S →+* T), Function.Injective φ → (↑s : Set T) ⊆ Set.range φ → ∃ w : Spec (CommRingCat.of S) ⟶ X, Spec.map (CommRingCat.ofHom φ) ≫ w = v := by sorry
