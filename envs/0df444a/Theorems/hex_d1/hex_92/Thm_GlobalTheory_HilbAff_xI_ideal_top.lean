-- Prove2me | Theorems.hex_d1.hex_92.Thm_GlobalTheory_HilbAff_xI_ideal_top
-- name    : GlobalTheory.HilbAff.xI_ideal_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:06:41.219198+00:00
-- url     : https://prove2.me/theorems/d192a844-e411-4069-aec3-8f22d3ed50d8
-- title:
--   Hilb Aff: x I ideal top
-- statement:
--   The Hilb Aff construction uses the x I ideal top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertIdealSheafOfQuotientIdealTop.lean#L8-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertIdealSheafOfQuotientIdealTop.lean#L8-L58

import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.xI_ideal_top (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (J : Ideal (C ⊗[A] B)) :
    (GlobalTheory.HilbAff.xI A B C J).ideal ⟨⊤, isAffineOpen_top _⟩ = J.map (GlobalTheory.HilbAff.psi A B C) := by sorry
