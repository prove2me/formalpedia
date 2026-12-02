-- Prove2me | Theorems.hex_bd.hex_9a.Thm_APSCounting893_Main_zero_inclusive_varying_field_trailing_test_in_ch
-- name    : APSCounting893.Main.zero_inclusive_varying_field_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:32:05.689293+00:00
-- url     : https://prove2.me/theorems/bd9af936-2de2-573c-b073-ad0d8d90e127
-- title:
--   Uniform trailing-coefficient zero test including zero polynomials and varying coefficient rings
-- statement:
--   For each input word $x$, let $R_x\in K_x[\epsilon,w,t,T]$, where $K_x$ is any commutative ring and may depend on $x$. Suppose a polynomial-time computable binary degree bound $D(x)$ bounds the total degree of $R_x$, and a single Counting Hierarchy language answers whether any requested coefficient of $R_x$ is zero. Then one total language $L$ in the Counting Hierarchy satisfies
--   $$
--   L(x)\iff \bigl(\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_{\epsilon}R_x\bigr)(0,0,0,0)=0.
--   $$
--   The statement includes $R_x=0$ and does not require a nonzero or nontrivial-ring promise. The hierarchy level is fixed for the family; it does not depend on the characteristic, coefficient ring or individual input.
--
--   This extends the source trailing-coefficient test to arbitrary zero patterns and zero polynomials, which is useful when constructing one total language for succinct finite-field inputs.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.5 and its bounded coefficient-support test, printed p. 26; Remark 6.7, printed p. 27. Generalization allowing zero polynomials, proved by a high-epsilon-degree marker. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.zero_inclusive_varying_field_trailing_test_in_ch
    (K : Word → Type) [∀ x,CommRing (K x)]
    (R : ∀ x,MvPolynomial (Fin 4) (K x)) (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hRD : ∀ x,(R x).totalDegree≤D x)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e,Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e=0) :
    ∃ L : Language,InCountingHierarchy L ∧ ∀ x,L x ↔
      MvPolynomial.eval (fun _ => (0:K x)) (nestedTrailing [0,1,2] (R x))=0 := by sorry
