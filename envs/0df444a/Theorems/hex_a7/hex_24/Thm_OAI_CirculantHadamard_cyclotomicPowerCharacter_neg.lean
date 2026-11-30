-- Prove2me | Theorems.hex_a7.hex_24.Thm_OAI_CirculantHadamard_cyclotomicPowerCharacter_neg
-- name    : OAI.CirculantHadamard.cyclotomicPowerCharacter_neg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:18:11.236491+00:00
-- url     : https://prove2.me/theorems/a7244ead-2c1b-4571-9ad7-0ba03daac69f
-- title:
--   Conjugation inverts the cyclotomic character
-- statement:
--   Let $A$ be a commutative ring and $n>0$, and suppose $A[X]/(\Phi_n(X))$ is a domain of characteristic zero; let $\zeta$ be the class of $X$ and $\sigma$ the automorphism with $\sigma(\zeta)=\zeta^{n-1}$. For every $a\in\mathbb Z/n$,
--   $$
--   \zeta^{-a}=\sigma\bigl(\zeta^{a}\bigr),
--   $$
--   with exponents read in $\{0,\dots,n-1\}$.
--
--   The root-inverting conjugation acts on the cyclotomic character as $a\mapsto-a$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/CyclotomicIntegerEvaluation.lean#L50-L77

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation

open OAI OAI.CirculantHadamard
universe uA
open Polynomial
open scoped BigOperators
variable (A : Type uA) [CommRing A] (n : ℕ) [NeZero n]
variable (hn : 0 < n)
variable [IsDomain (AdjoinRoot (cyclotomic n A))]
variable [CharZero (AdjoinRoot (cyclotomic n A))]

theorem OAI.CirculantHadamard.cyclotomicPowerCharacter_neg (a : ZMod n) :
    CyclicPolynomial.powerCharacter n (AdjoinRoot.root (cyclotomic n A))
        (RamifiedConjugation.root_pow_order A n) (Multiplicative.ofAdd (-a)) =
      RamifiedConjugation.cyclotomicConjugation A n hn
        (CyclicPolynomial.powerCharacter n (AdjoinRoot.root (cyclotomic n A))
          (RamifiedConjugation.root_pow_order A n) (Multiplicative.ofAdd a)) := by sorry
