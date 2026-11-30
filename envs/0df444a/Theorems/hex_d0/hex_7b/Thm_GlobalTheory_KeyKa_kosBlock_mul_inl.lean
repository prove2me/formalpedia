-- Prove2me | Theorems.hex_d0.hex_7b.Thm_GlobalTheory_KeyKa_kosBlock_mul_inl
-- name    : GlobalTheory.KeyKa.kosBlock_mul_inl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T17:49:27.242811+00:00
-- url     : https://prove2.me/theorems/d07bdeca-1738-42d3-8eef-8d8e7656f01e
-- title:
--   Key Ka: kos Block mul inl
-- statement:
--   The Key Ka construction uses the kos Block mul inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosBlockMulKosD.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosBlockMulKosD.lean#L94-L101

import Mathlib
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_DegProd
import Definitions.hex_63.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfSupport
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyKa
variable {R : Type} [CommRing R] {g d : ℕ} {N : ℕ → ℕ}

theorem GlobalTheory.KeyKa.kosBlock_mul_inl (C : ∀ j, Matrix (Fin (N j)) (Fin (N j)) R) (P : Matrix (Fin d) (Fin d) R)
    (D : Matrix (KIx g d N) (KIx g d N) R) (I : Finset (Fin g)) (a : Fin (N I.card)) (q : KIx g d N) :
    (kosBlock C P * D : Matrix (KIx g d N) (KIx g d N) R) (.inl ⟨I, a⟩) q = ∑ c, C I.card a c * D (.inl ⟨I, c⟩) q := by sorry
