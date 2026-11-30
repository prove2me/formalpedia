-- Prove2me | Theorems.hex_6a.hex_24.Thm_GlobalTheory_T_algebraEtale_of_separable_charpoly_mulLeft
-- name    : GlobalTheory.T.algebraEtale_of_separable_charpoly_mulLeft
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:57.282347+00:00
-- url     : https://prove2.me/theorems/6a2459d7-092e-5fde-94e7-f144c23782de
-- title:
--   T: algebra Etale of separable charpoly mul Left
-- statement:
--   The T construction uses the algebra Etale of separable charpoly mul Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraEtaleOfSeparableCharpolyMulLeftStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraEtaleOfSeparableCharpolyMulLeftStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeft
import Mathlib
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebraEtale_of_separable_charpoly_mulLeft : ∀ (E A : Type) [Field E] [CommRing A] [Algebra E A] [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable → Algebra.Etale E A := by sorry
