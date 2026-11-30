-- Prove2me | Theorems.hex_71.hex_97.Thm_GlobalTheory_KZ_MonExp_C_mul_mon
-- name    : GlobalTheory.KZ.MonExp.C_mul_mon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:44.67753+00:00
-- url     : https://prove2.me/theorems/71973d0f-d10a-46b4-b5c2-6beadef33c78
-- title:
--   Mon Exp: C mul mon
-- statement:
--   The Mon Exp construction uses the C mul mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L28-L30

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

theorem GlobalTheory.KZ.MonExp.C_mul_mon (R : Type) [CommRing R] (w : ℕ) (i : Fin (w + 1)) (c : R) :
    MvPolynomial.C c * mon R w i = MvPolynomial.monomial (ex w i) c := by sorry
