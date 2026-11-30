-- Prove2me | Theorems.hex_d4.hex_b3.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_grid_circuit
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.grid_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:08.247402+00:00
-- url     : https://prove2.me/theorems/d4b33008-6c4d-537c-b1ee-47c341614428
-- title:
--   Arithmetic circuits for bicubic interpolation of a polynomial-time grid labelling (FGHS22 §4.2–4.4)
-- statement:
--   Let `lab` be a polynomial-time function that assigns to every instance $s$ and every grid point $(X,Y)$ a label (a colour and an arrow, decoded by `ptDecode`), let $N(s)\ge1$ and $\varepsilon(s)>0$ be polynomial-time computable, and let $D_s(X,Y)$ be the corner data of the labelled point: the value of its colour regime at $(X,Y)$ and the gradient $-\tfrac12\cdot$(arrow).
--
--   Then there is a polynomial-time map sending $s$ to a valid instance $C$ of promise 2D-KKT on $[0,1]^2$ with tolerance $\varepsilon(s)$. Its well-behaved arithmetic circuit computes, for every $x\in[0,1]^2$,
--
--   $$f_C(x)=\frac{F_s(Nx_1,Nx_2)}{N},\qquad \nabla f_C(x)=\nabla F_s(Nx_1,Nx_2),$$
--
--   where $F_s$ is the bicubic interpolation of $D_s$ on the grid $\{0,\dots,N\}^2$.
--
--   This is the construction of FGHS22 §4.2–§4.4. The circuit finds the small square containing $Nx$ by bit extraction with comparison gates, and evaluates the labelling with a Boolean circuit simulated by min/max gates. It then selects the regime values with min/max (no extra multiplication depth) and evaluates the bicubic Hermite interpolation (Eq. (5)). The validity promise (Lipschitz value and gradient, Taylor bound) holds with $L=N\cdot2^{10}(B+1)$ by Lemma 4.2 and the rescaling of §4.4.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.2 (bicubic interpolation, Eq. (3)–(5), Lemma 4.2) and Section 4.4 (rescaling, arithmetic circuit construction), pp. 39–45

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_e7.hex_00.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Colour
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem grid_circuit (lab : List (Option (Bool ⊕ Bool)) → List Bool) (hlab : PolyTime lab)
    (Nn : List Bool → ℕ) (hNn : PolyTime (fun s => encNat (Nn s))) (hN1 : ∀ s, 1 ≤ Nn s)
    (eps : List Bool → ℚ) (heps : PolyTime (fun s => encRat (eps s))) (heps0 : ∀ s, 0 < eps s) :
    ∃ F : List Bool → List Bool, PolyTime F ∧ ∀ s, ∃ C : KKTInstance, F s = encKKT C ∧ C.Valid ∧
      C.epsilon = eps s ∧
      ∀ x : Fin 2 → ℝ, InCube x →
        kktF C x = gridF (fun X Y => ptCorner (ptDecode (lab (pairCode s (encNat X.toNat ++ encNat Y.toNat))))
            (Nn s) X Y) (Nn s) (Nn s * x 0) (Nn s * x 1) / Nn s ∧
        kktGrad C x 0 = gridFx (fun X Y => ptCorner (ptDecode (lab (pairCode s (encNat X.toNat ++ encNat Y.toNat))))
            (Nn s) X Y) (Nn s) (Nn s * x 0) (Nn s * x 1) ∧
        kktGrad C x 1 = gridFy (fun X Y => ptCorner (ptDecode (lab (pairCode s (encNat X.toNat ++ encNat Y.toNat))))
            (Nn s) X Y) (Nn s) (Nn s * x 0) (Nn s * x 1) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
