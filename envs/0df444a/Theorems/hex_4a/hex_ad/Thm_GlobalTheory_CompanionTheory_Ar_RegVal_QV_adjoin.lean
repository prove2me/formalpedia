-- Prove2me | Theorems.hex_4a.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_RegVal_QV_adjoin
-- name    : GlobalTheory.CompanionTheory.Ar.RegVal.QV.adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:11:10.207224+00:00
-- url     : https://prove2.me/theorems/4aad4e2d-d734-4737-958a-bdcb51446eef
-- title:
--   QV: adjoin
-- statement:
--   The QV construction uses the adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L85-L91

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_e0.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubringCoordsComplexValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RegVal
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {i : Ω →+* Ω'} {W : Subring Ω'} {φ : W →+* ℂ} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.RegVal.QV.adjoin (hz : genPt ξ ⤳ centre z) {S : Set Ω} (hS : ∀ n ∈ S, QV i W φ ξ z n) {a : Ω}
    (ha : a ∈ Algebra.adjoin ℤ S) : QV i W φ ξ z a := by sorry
