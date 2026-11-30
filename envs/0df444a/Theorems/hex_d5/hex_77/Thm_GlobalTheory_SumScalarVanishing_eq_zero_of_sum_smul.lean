-- Prove2me | Theorems.hex_d5.hex_77.Thm_GlobalTheory_SumScalarVanishing_eq_zero_of_sum_smul
-- name    : GlobalTheory.SumScalarVanishing.eq_zero_of_sum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:40:18.0874+00:00
-- url     : https://prove2.me/theorems/d5773888-1140-4110-ac9c-1f428cb0fbef
-- title:
--   Sum Scalar Vanishing: eq zero of sum smul
-- statement:
--   The Sum Scalar Vanishing construction uses the eq zero of sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L10-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean#L10-L97

import Mathlib
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SumScalarVanishing
variable {F C E : Type} [Field F] [Ring C] [Algebra F C] [Field E] [Algebra F E]

theorem GlobalTheory.SumScalarVanishing.eq_zero_of_sum_smul [Algebra.IsCentral F C] [IsSimpleRing C] {n : ℕ} (hn : 0 < n)
    (ρ : C →+* Matrix (Fin n) (Fin n) E)
    (hρ : ∀ a : F, ρ (algebraMap F C a) = Matrix.scalar (Fin n) (algebraMap F E a))
    {ι : Type} (e : ι → E) (he : LinearIndependent F e) (s : Finset ι) :
    ∀ c : ι → C, ∑ i ∈ s, e i • ρ (c i) = 0 → ∀ i ∈ s, c i = 0 := by sorry
