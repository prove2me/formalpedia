-- Prove2me | Theorems.hex_b6.hex_d7.Thm_UpperTheory_V_CongNum_trace_eq_sum_of_inv
-- name    : UpperTheory.V.CongNum.trace_eq_sum_of_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:55.991496+00:00
-- url     : https://prove2.me/theorems/b6d75d62-7f9f-5677-9dde-8dd74ce01306
-- title:
--   Cong Num: trace eq sum of inv
-- statement:
--   The Cong Num construction uses the trace eq sum of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L69-L76

import Mathlib
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_99.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CongNum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.CongNum

theorem UpperTheory.V.CongNum.trace_eq_sum_of_inv {K : Type} [Field K] (ι : K ≃+* ℂ) {n : ℕ} (g : GL (Fin n) K) (B : Multiset ℂ)
    (h : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.map ι.toRingHom = ((B.map (·⁻¹)).map fun b => X - C b).prod) :
    (g : Matrix (Fin n) (Fin n) K).trace = ι.symm B.sum := by sorry
