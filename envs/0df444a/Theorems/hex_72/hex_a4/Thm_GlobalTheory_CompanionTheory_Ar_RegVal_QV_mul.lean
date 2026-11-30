-- Prove2me | Theorems.hex_72.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_RegVal_QV_mul
-- name    : GlobalTheory.CompanionTheory.Ar.RegVal.QV.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:08.204301+00:00
-- url     : https://prove2.me/theorems/72a48fcb-6b72-40c3-8d5a-f60b404175cc
-- title:
--   QV: mul
-- statement:
--   The QV construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L60-L67

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_e0.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubringCoordsComplexValue
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul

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

theorem GlobalTheory.CompanionTheory.Ar.RegVal.QV.mul {a b : Ω} (ha : QV i W φ ξ z a) (hb : QV i W φ ξ z b) : QV i W φ ξ z (a * b) := by sorry
