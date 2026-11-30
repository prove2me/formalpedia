-- Prove2me | Theorems.hex_50.hex_fb.Thm_GlobalTheory_groupAlgebra_coeff_mul_fintype
-- name    : GlobalTheory.groupAlgebra_coeff_mul_fintype
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:07:45.716588+00:00
-- url     : https://prove2.me/theorems/50fbe2a1-ebe5-5b4b-b343-c53be2078a9b
-- title:
--   Global Theory: group Algebra coeff mul fintype
-- statement:
--   The Global Theory construction uses the group Algebra coeff mul fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonoidAlgebraExistsRightInvOfMapField.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonoidAlgebraExistsRightInvOfMapField.lean#L7-L19

import Mathlib
import Definitions.hex_6c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonoidAlgebraExistsRightInvOfMapField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MonoidAlgebra

theorem GlobalTheory.groupAlgebra_coeff_mul_fintype {R G : Type} [CommRing R] [Group G] [Fintype G]
    (x y : MonoidAlgebra R G) (a : G) :
    (x * y).coeff a = ∑ c : G, x.coeff (a * c⁻¹) * y.coeff c := by sorry
