-- Prove2me | Theorems.hex_4a.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_iff_of_isCptGen
-- name    : GlobalTheory.CompanionTheory.Ar.unitAt_iff_of_isCptGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:07.748607+00:00
-- url     : https://prove2.me/theorems/4a837f7b-edaa-48fc-97ec-fd2e06232c4c
-- title:
--   Ar: unit At iff of is Cpt Gen
-- statement:
--   The Ar construction uses the unit At iff of is Cpt Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ZmodTorsorBaseChangeTransportPoint.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ZmodTorsorBaseChangeTransportPoint.lean#L8-L16

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_53.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZmodTorsorBaseChangeTransportPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.unitAt_iff_of_isCptGen {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (h : IsCptGen ξ) (p : Cpt ξ) (a : Ω) :
    unitAt ξ p a ↔ ∃ u, IsUnit u ∧ genMap ξ p u = a := by sorry
