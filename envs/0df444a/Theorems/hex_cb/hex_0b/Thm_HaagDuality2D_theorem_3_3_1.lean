-- Prove2me | Theorems.hex_cb.hex_0b.Thm_HaagDuality2D_theorem_3_3_1
-- name    : HaagDuality2D.theorem_3_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:35.529004+00:00
-- url     : https://prove2.me/theorems/cb0b4e86-cd5c-52a4-99e6-95b38bacb1f7
-- title:
--   Theorem 3.3.1 — the pulling-through element $\Omega$ and the weights $\xi_L,\xi_R,\xi$ (corrected: typo $\hat\xi_L\to\hat\xi_R$ in (6))
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra, and let $\Omega=\imath^{-1}g_L^{-1}hg_L^{-1}$, $J^L(x)=g_L^{-1}S(x)g_L$, $J^R(x)=g_LS^{-1}(x)g_L^{-1}$, $\xi_L=\imath^{1/2}\jmath^{1/2}g_L$, $\xi_R=\imath^{1/2}\jmath^{1/2}g_R$, $\xi=\xi_L\xi_R$ be the elements of Appendix B.3, $\omega\in A^*$ the dual analogue of $\Omega$, and $\hat\xi_L,\hat\xi_R\in A^*$ those of $\xi_L,\xi_R$. Then:
--   1. $\Omega$ is cocentral and non-degenerate, defines a positive functional on $A^*$ ($\langle\phi^*\phi,\Omega\rangle\ge0$), satisfies $\Omega^2=\Omega^*=S(\Omega)=J(\Omega)=\Omega$, and the linear maps $J^L,J^R$ satisfy the pulling-through identities $J^L(x)\Omega_{(1)}\otimes\Omega_{(2)}=\Omega_{(1)}\otimes x\Omega_{(2)}$ and $\Omega_{(1)}J^R(y)\otimes\Omega_{(2)}=\Omega_{(1)}\otimes\Omega_{(2)}y$;
--   2. $J^L,J^R$ are involutive algebra antihomomorphisms and $\omega\circ J=\omega\circ J^L=\omega\circ J^R=\omega\circ S=\omega$;
--   3. $\xi$ is invertible and positive, $\langle\omega,\xi^{1/2}J(\Omega_{(1)})\xi^{1/2}x\rangle\Omega_{(2)}=x$ for all $x$, $J^L(x)=\xi^{-1/2}J(x)\xi^{1/2}$, $J^R(x)=\xi^{1/2}J(x)\xi^{-1/2}$, and $\langle\omega,\Omega_{(1)}\rangle\Omega_{(2)}=\xi^{-1}$;
--   4. $\xi_L\in A^L$ and $\xi_R=J(\xi_L)\in A^R$ are positive and invertible, $\xi=\xi_L\xi_R$, $J(\xi)=\xi$, and $\Delta^{(n)}(\xi)=\xi_L1_{(1)}\otimes1_{(2)}\otimes\cdots\otimes1_{(n)}\otimes\xi_R1_{(n+1)}$ for every $n\ge1$;
--   5. $x\xi^{1/2}J(\Omega_{(1)})\otimes\Omega_{(2)}=\xi^{1/2}J(\Omega_{(1)})\otimes\Omega_{(2)}x$ and $J(\Omega_{(1)})\xi^{1/2}y\otimes\Omega_{(2)}=J(\Omega_{(1)})\xi^{1/2}\otimes y\Omega_{(2)}$;
--   6. $\xi_Rx=\langle\hat\xi_L,x_{(2)}\rangle x_{(1)}$, $\xi_Lx=\langle\hat\xi_L,x_{(1)}\rangle x_{(2)}$, $x\xi_L=\langle\hat\xi_R,x_{(1)}\rangle x_{(2)}$, $x\xi_R=\langle\hat\xi_R,x_{(2)}\rangle x_{(1)}$;
--   7. with $g:=\xi_L\xi_R^{-1}$: $\langle\omega,g^{1/2}x_{(2)}g^{1/2}J(x_{(3)})\rangle x_{(1)}=x$ and $\langle\omega,g^{-1/2}J(x_{(1)})g^{-1/2}x_{(2)}\rangle x_{(3)}=x$.
--
--   These identities are the algebraic content of the pulling-through moves of matrix product operators that drive every later proof.
--
--   Differences from the source:
--   - generalization: existence of $\Omega$, $J^L$, $J^R$, $\xi$, $\xi_L$, $\xi_R$ with the listed properties → the explicit elements of Appendix B.3 have the listed properties; reason: Appendix B.3 restates the theorem for these elements; the statement implies the existence claims
--   - correction: item (6): 'Let $\hat\xi_L$, $\hat\xi_L$ and $\hat\xi$ stand for their dual analogues' → $\hat\xi_L$, $\hat\xi_R$ (dual analogues of $\xi_L$, $\xi_R$); reason: typo: the identities of (6) use $\hat\xi_R$, and Appendix B.3 (6) lists $\hat\xi,\hat\xi_L,\hat\xi_R$
--   - encoding: Sweedler expressions such as $\Delta^{(n)}(\xi)=\xi_L1_{(1)}\otimes\cdots\otimes\xi_R1_{(n+1)}$ → identities in $A\otimes A$, $(A\otimes A)\otimes A$, or, for $\Delta^{(n)}$, paired with arbitrary functionals $f_1,\dots,f_{n+1}$ as convolution products; reason: elements of a finite tensor power are determined by their pairings with product functionals
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 16, Theorem 3.3.1 (pp. 16-17; explicit elements of Appendix B.3, p. 67)

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Theorem 3.3.1, for the explicit elements of Appendix B.3 (`Ω`, `ω`, `J^L`, `J^R`, `ξ_L`,
`ξ_R`, `ξ`), which are the witnesses of its existence statements. -/
theorem theorem_3_3_1 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) :
    -- (1)
    (P.hA.IsCocentral P.Omega ∧ P.hA.IsNondegenerate P.Omega ∧
      (∀ φ : B, 0 ≤ P.pair (star φ * φ) P.Omega) ∧
      P.Omega * P.Omega = P.Omega ∧ star P.Omega = P.Omega ∧
      P.hA.antipode P.Omega = P.Omega ∧ P.J P.Omega = P.Omega ∧
      IsLinearMap ℂ P.JL ∧ IsLinearMap ℂ P.JR ∧
      (∀ x : A, TensorProduct.map (LinearMap.mulLeft ℂ (P.JL x)) LinearMap.id (P.hA.comul P.Omega) =
        TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ x) (P.hA.comul P.Omega)) ∧
      (∀ y : A, TensorProduct.map (LinearMap.mulRight ℂ (P.JR y)) LinearMap.id (P.hA.comul P.Omega) =
        TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ y) (P.hA.comul P.Omega))) ∧
    -- (2)
    ((∀ x : A, P.JL (P.JL x) = x) ∧ (∀ x y : A, P.JL (x * y) = P.JL y * P.JL x) ∧
      (∀ x : A, P.JR (P.JR x) = x) ∧ (∀ x y : A, P.JR (x * y) = P.JR y * P.JR x) ∧
      (∀ x : A, P.pair P.omega (P.J x) = P.pair P.omega x ∧
        P.pair P.omega (P.JL x) = P.pair P.omega x ∧
        P.pair P.omega (P.JR x) = P.pair P.omega x ∧
        P.pair P.omega (P.hA.antipode x) = P.pair P.omega x)) ∧
    -- (3)
    (IsUnit P.xi ∧ 0 ≤ P.xi ∧
      (∀ x : A, slotL (P.pair P.omega ∘ₗ LinearMap.mulRight ℂ (P.xi ^ ((1 / 2) : ℝ) * x) ∘ₗ
          LinearMap.mulLeft ℂ (P.xi ^ ((1 / 2) : ℝ)) ∘ₗ P.J) (P.hA.comul P.Omega) = x) ∧
      (∀ x : A, P.JL x = P.xi ^ (-(1 / 2) : ℝ) * P.J x * P.xi ^ ((1 / 2) : ℝ)) ∧
      (∀ x : A, P.JR x = P.xi ^ ((1 / 2) : ℝ) * P.J x * P.xi ^ (-(1 / 2) : ℝ)) ∧
      slotL (P.pair P.omega) (P.hA.comul P.Omega) = Ring.inverse P.xi) ∧
    -- (4)
    (P.xiL ∈ P.hA.AL ∧ P.xiR ∈ P.hA.AR ∧ P.xiR = P.J P.xiL ∧
      0 ≤ P.xiL ∧ IsUnit P.xiL ∧ 0 ≤ P.xiR ∧ IsUnit P.xiR ∧
      P.xi = P.xiL * P.xiR ∧ P.J P.xi = P.xi ∧
      ∀ (f g : A →ₗ[ℂ] ℂ) (mid : List (A →ₗ[ℂ] ℂ)),
        P.convList (f :: (mid ++ [g])) P.xi =
          P.convList ((f ∘ₗ LinearMap.mulLeft ℂ P.xiL) :: (mid ++ [g ∘ₗ LinearMap.mulLeft ℂ P.xiR])) 1) ∧
    -- (5)
    ((∀ x : A,
        TensorProduct.map (LinearMap.mulLeft ℂ x ∘ₗ LinearMap.mulLeft ℂ (P.xi ^ ((1 / 2) : ℝ)) ∘ₗ P.J)
          LinearMap.id (P.hA.comul P.Omega) =
        TensorProduct.map (LinearMap.mulLeft ℂ (P.xi ^ ((1 / 2) : ℝ)) ∘ₗ P.J)
          (LinearMap.mulRight ℂ x) (P.hA.comul P.Omega)) ∧
      (∀ y : A,
        TensorProduct.map (LinearMap.mulRight ℂ (P.xi ^ ((1 / 2) : ℝ) * y) ∘ₗ P.J)
          LinearMap.id (P.hA.comul P.Omega) =
        TensorProduct.map (LinearMap.mulRight ℂ (P.xi ^ ((1 / 2) : ℝ)) ∘ₗ P.J)
          (LinearMap.mulLeft ℂ y) (P.hA.comul P.Omega))) ∧
    -- (6)
    (∀ x : A,
      P.xiR * x = slotR (P.pair P.xiLhat) (P.hA.comul x) ∧
      P.xiL * x = slotL (P.pair P.xiLhat) (P.hA.comul x) ∧
      x * P.xiL = slotL (P.pair P.xiRhat) (P.hA.comul x) ∧
      x * P.xiR = slotR (P.pair P.xiRhat) (P.hA.comul x)) ∧
    -- (7), with g := ξ_L ξ_R⁻¹
    (∀ x : A,
      (TensorProduct.rid ℂ A)
        (LinearMap.lTensor A
          (P.pair P.omega ∘ₗ LinearMap.mul' ℂ A ∘ₗ
            TensorProduct.map
              (LinearMap.mulLeft ℂ ((P.xiL * Ring.inverse P.xiR) ^ ((1 / 2) : ℝ)) ∘ₗ
                LinearMap.mulRight ℂ ((P.xiL * Ring.inverse P.xiR) ^ ((1 / 2) : ℝ)))
              P.J)
          (TensorProduct.assoc ℂ A A A (LinearMap.rTensor A P.hA.comul (P.hA.comul x)))) = x ∧
      (TensorProduct.lid ℂ A)
        (LinearMap.rTensor A
          (P.pair P.omega ∘ₗ LinearMap.mul' ℂ A ∘ₗ
            TensorProduct.map
              (LinearMap.mulLeft ℂ ((P.xiL * Ring.inverse P.xiR) ^ (-(1 / 2) : ℝ)) ∘ₗ
                LinearMap.mulRight ℂ ((P.xiL * Ring.inverse P.xiR) ^ (-(1 / 2) : ℝ)) ∘ₗ P.J)
              LinearMap.id)
          (LinearMap.rTensor A P.hA.comul (P.hA.comul x))) = x) := by sorry

end HaagDuality2D
