-- Prove2me | Theorems.hex_99.hex_c5.Thm_GlobalTheory_etale_of_separable_charpoly_mulLeft
-- name    : GlobalTheory.etale_of_separable_charpoly_mulLeft
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:48:33.965337+00:00
-- url     : https://prove2.me/theorems/99c5301b-63df-567e-a61e-cbfe141cbc28
-- title:
--   Global Theory: etale of separable charpoly mul Left
-- statement:
--   The Global Theory construction uses the etale of separable charpoly mul Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraEtaleOfSeparableCharpolyMulLeft.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraEtaleOfSeparableCharpolyMulLeft.lean#L9-L48

import Mathlib
import Definitions.hex_36.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_f7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.etale_of_separable_charpoly_mulLeft (E A : Type) [Field E] [CommRing A] [Algebra E A]
    [Module.Finite E A] (g : A) (h : (LinearMap.mulLeft E g).charpoly.Separable) :
    Algebra.Etale E A := by sorry
