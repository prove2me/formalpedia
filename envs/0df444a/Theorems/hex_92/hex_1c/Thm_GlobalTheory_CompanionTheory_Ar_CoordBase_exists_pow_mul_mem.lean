-- Prove2me | Theorems.hex_92.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_exists_pow_mul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.CoordBase.exists_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:22:31.625787+00:00
-- url     : https://prove2.me/theorems/921c4632-1830-4e5c-835d-952445cfb06a
-- title:
--   Coord Base: exists pow mul mem
-- statement:
--   The Coord Base construction uses the exists pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L54-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L54-L87

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.CoordBase.exists_pow_mul_mem {U : X.Opens} (hU : IsAffineOpen U) (hg : genPt ξ ∈ U)
    (hc : ∀ q ∈ U, genPt ξ ⤳ q) (f : Γ(X, U)) (a : Ω)
    (ha : ∀ (q : X) (hq : q ∈ U), IsUnit (X.presheaf.germ U q hq f) → a ∈ regAt ξ ⟨q, hc q hq⟩) :
    ∃ (n : ℕ) (b : Γ(X, U)), val U hg b = val U hg f ^ n * a := by sorry
