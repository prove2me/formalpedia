-- Prove2me | Theorems.hex_56.hex_d8.Thm_FullHolant_Supplement_eq_F_quaternary_contraction_matrices
-- name    : FullHolant.Supplement.eq_F_quaternary_contraction_matrices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:12:13.358699+00:00
-- url     : https://prove2.me/theorems/56d8f0bc-ca75-58f5-87cc-af0a0d31d372
-- title:
--   Quaternary contraction matrices $H^{\pm}_{ij}(s)$ for even and odd Walsh parity (Sections F.6.4.3, F.6.5.2)
-- statement:
--   These are the explicit phase- and reflection-contraction matrices of a quaternary Walsh tensor of fixed parity, used in Sections F.6.4.3 and F.6.5.2.
--
--   Let $\tilde q:\{0,1\}^4\to\mathbb C$ be a quaternary tensor in Walsh coordinates, let $(i,j,k,l)$ be an ordering of $[4]$, and let $s\in\mathbb C$. Contract the variables $i,j$ with one of the kernels of Equation (F.17),
--   $$K^+(s)=D(-s)=\begin{pmatrix}1&0\\0&-s\end{pmatrix},\qquad K^-(s)=D(-s)X=\begin{pmatrix}0&1\\-s&0\end{pmatrix}.$$
--   The result is the $2\times2$ matrix indexed by the residual bits $(b_k,b_l)$:
--   $$H^{\pm}_{ij}(s)_{b_k b_l}=\sum_{b_i,b_j\in\{0,1\}}K^{\pm}(s)_{b_i b_j}\,\tilde q(b_i,b_j,b_k,b_l).$$
--
--   1. **Even parity.** Suppose $\tilde q$ is supported on strings of even Hamming weight, and write $p=\tilde q_{0000}$, $t=\tilde q_{1111}$ and $x_{ab}=\tilde q(\mathbf 1_{\{a,b\}})$ as in Equation (F.21). Then
--   $$H^+_{ij}(s)=\begin{pmatrix}p-s\,x_{ij}&0\\0&x_{kl}-s\,t\end{pmatrix},\qquad H^-_{ij}(s)=\begin{pmatrix}0&x_{jl}-s\,x_{il}\\x_{jk}-s\,x_{ik}&0\end{pmatrix}.$$
--   2. **Odd parity.** Suppose $\tilde q$ is supported on strings of odd Hamming weight, and write $u_a=\tilde q(e_a)$ and $v_a=\tilde q(\mathbf 1_4\oplus e_a)$. Then
--   $$H^+_{ij}(s)=\begin{pmatrix}0&u_l-s\,v_k\\u_k-s\,v_l&0\end{pmatrix},\qquad H^-_{ij}(s)=\begin{pmatrix}u_j-s\,u_i&0\\0&v_i-s\,v_j\end{pmatrix}.$$
--
--   Applying the phase-pencil relation (Lemma F.6.13) to these matrices yields the coefficient relations $R_N(p,x_{ij},x_{kl},t)$ and $R_N(x_{jk},x_{ik},x_{jl},x_{il})$ in the even case, and $R_N(u_k,v_l,u_l,v_k)$ and $R_N(u_j,u_i,v_i,v_j)$ in the odd case. These relations feed the dihedral quaternary classification, Proposition F.6.18.
--
--   **Formalization Note.** The ordering $(i,j,k,l)$ is given by four pairwise distinct elements of `Fin 4`. The string with prescribed bits at $i,j,k,l$ is supplied as a function `a` characterized by its four values. Parity is the residue of $\sum_m x_m$ modulo $2$. The kernel entries are written as `if` expressions on Booleans, with bit $0$ as `false`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Section F.6.4.3, Equation (F.21) and the phase-contraction matrix H^+_{ij}(s), p.F-39 (PDF p.57); Section F.6.5.2, the reflection-contraction matrix H^-_{ij}(s) and the odd-parity coordinates u_i, v_i with relations R_N(u_k,v_l,u_l,v_k), R_N(u_j,u_i,v_i,v_j), p.F-42 (PDF p.60); kernels from Equation (F.17), p.F-37.

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem eq_F_quaternary_contraction_matrices (q : (Fin 4 → Bool) → ℂ) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a : Bool → Bool → Bool → Bool → Fin 4 → Bool)
    (ha : ∀ bi bj bk bl, a bi bj bk bl i = bi ∧ a bi bj bk bl j = bj ∧
      a bi bj bk bl k = bk ∧ a bi bj bk bl l = bl) (s : ℂ) :
    ((∀ x, q x ≠ 0 → (∑ m, (x m).toNat) % 2 = 0) →
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then (if bi then -s else 1) else 0) * q (a bi bj bk bl) =
          if bk = bl then
            (if bk then q (fun m => decide (m = k ∨ m = l)) - s * q (fun _ => true)
              else q (fun _ => false) - s * q (fun m => decide (m = i ∨ m = j)))
          else 0) ∧
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then 0 else (if bi then -s else 1)) * q (a bi bj bk bl) =
          if bk = bl then 0
          else
            (if bk then q (fun m => decide (m = j ∨ m = k)) - s * q (fun m => decide (m = i ∨ m = k))
              else q (fun m => decide (m = j ∨ m = l)) - s * q (fun m => decide (m = i ∨ m = l))))) ∧
    ((∀ x, q x ≠ 0 → (∑ m, (x m).toNat) % 2 = 1) →
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then (if bi then -s else 1) else 0) * q (a bi bj bk bl) =
          if bk = bl then 0
          else
            (if bk then q (fun m => decide (m = k)) - s * q (fun m => decide (m ≠ l))
              else q (fun m => decide (m = l)) - s * q (fun m => decide (m ≠ k)))) ∧
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then 0 else (if bi then -s else 1)) * q (a bi bj bk bl) =
          if bk = bl then
            (if bk then q (fun m => decide (m ≠ i)) - s * q (fun m => decide (m ≠ j))
              else q (fun m => decide (m = j)) - s * q (fun m => decide (m = i)))
          else 0)) := by sorry

end FullHolant.Supplement
