-- Prove2me | Theorems.hex_4c.hex_99.Thm_UpperTheory_V_CongNum_trace_eq_sum
-- name    : UpperTheory.V.CongNum.trace_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:27.691605+00:00
-- url     : https://prove2.me/theorems/4c990bac-ae35-5724-961a-4037415fd961
-- title:
--   Cong Num: trace eq sum
-- statement:
--   The Cong Num construction uses the trace eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L61-L67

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

theorem UpperTheory.V.CongNum.trace_eq_sum {K : Type} [Field K] (ι : K ≃+* ℂ) {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (B : Multiset ℂ)
    (h : g.charpoly.map ι.toRingHom = (B.map fun b => X - C b).prod) : g.trace = ι.symm B.sum := by sorry
