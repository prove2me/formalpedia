-- Prove2me | Theorems.hex_7c.hex_54.Thm_P2M_GlobalTheory_KZ_MonExp_map__b33f1fb98fb1
-- name    : P2M_GlobalTheory_KZ_MonExp_map__b33f1fb98fb1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:28:40.223423+00:00
-- url     : https://prove2.me/theorems/7c5470ba-b49e-49fb-99d5-6df7ec75da70
-- title:
--   P2 M Global Theory KZ Mon Exp map  b33f1fb98fb1: P2 M Global Theory KZ Mon Exp map  b33f1fb98fb1
-- statement:
--   The P2 M Global Theory KZ Mon Exp map  b33f1fb98fb1 construction uses the P2 M Global Theory KZ Mon Exp map  b33f1fb98fb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L89-L91

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MonExp

theorem P2M_GlobalTheory_KZ_MonExp_map__b33f1fb98fb1 (R : Type) [CommRing R] (w : ℕ) (m : Matrix (Fin 2) (Fin 2) ℤ) (k : Fin (w + 1)) :
    MvPolynomial.map (Int.castRingHom R) (slP m (mon ℤ w k)) = slP m (mon R w k) := by sorry

alias «GlobalTheory».«KZ».«MonExp».«map₃» := P2M_GlobalTheory_KZ_MonExp_map__b33f1fb98fb1
