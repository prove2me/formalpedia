-- Prove2me | Theorems.hex_d4.hex_61.Thm_IDPDilation_base_delta_gadget
-- name    : IDPDilation.base_delta_gadget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:23.508046+00:00
-- url     : https://prove2.me/theorems/d461cf12-461b-5c4f-9d77-c311725ede04
-- title:
--   The base-$\Delta$ encoding matrix $A_N$ expresses $x_2=Nx_1$ with coefficients in $\{-1,0,\dots,\Delta\}$ (Ligthart, Appendix A, eq. (22))
-- statement:
--   Let $m\ge1$ and $\Delta\ge0$, and let $N$ be a natural number with $N<\Delta^m$, written in base $\Delta$ as $N=\sum_{j=0}^{m-1}a_j(N)\Delta^j$ with digits $a_j(N)\in\{0,\dots,\Delta-1\}$. Define the $m\times m$ matrix
--
--   $$A_N=\begin{bmatrix}a_0(N)&a_1(N)&\cdots&a_{m-2}(N)&a_{m-1}(N)\\\Delta&-1&&&\\&\Delta&-1&&\\&&\ddots&\ddots&\\&&&\Delta&-1\end{bmatrix},$$
--
--   whose first row holds the digits of $N$ and whose row $i\ge1$ has $\Delta$ in column $i-1$ and $-1$ in column $i$. Then for all real $x_1\ge0$ and $x_2$:
--
--   $$x_2=N\,x_1\iff\exists\,y\in\mathbb R^{m-1}_{\ge0}:\ [A_N,\,-e_1]\begin{bmatrix}x_1\\y\\x_2\end{bmatrix}=0 .$$
--
--   Thus a single large coefficient $N\le\Delta^m-1$ can be simulated with coefficients from $\{-1,0,1,\dots,\Delta\}$ using $m-1$ auxiliary variables. This is the gadget behind the lower bounds of Propositions 22 and 24 on the dilation factor needed for the integer decomposition property.
--
--   **Formalization Note** The vector $(x_1;y)$ is written as $v\in\mathbb R^m$ with $v_0=x_1$, so the condition reads $A_Nv-x_2e_1=0$ with $v\ge0$; the digits are $a_j(N)=\lfloor N/\Delta^j\rfloor\bmod\Delta$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 30, the matrix A_N of eq. (22) and the sentence after it: 'for all x2, x1 ≥ 0 it holds that x2 = N x1 if and only if there exists y ∈ R^{m−1}_{≥0} such that [A_N, −e1][x1; y; x2] = 0' (cited as [Lig26] in the mission source, used for Proposition 22 and Proposition 24).

import Mathlib

namespace IDPDilation

theorem base_delta_gadget (m Δ N : ℕ) (hm : 1 ≤ m) (hN : N < Δ ^ m) (x1 x2 : ℝ)
    (hx1 : 0 ≤ x1) :
    x2 = N * x1 ↔ ∃ v : Fin m → ℝ, v ⟨0, hm⟩ = x1 ∧ (∀ j, 0 ≤ v j) ∧
      ∀ i : Fin m, ∑ j : Fin m,
        ((if i.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
          else if j.val + 1 = i.val then (Δ : ℤ) else if j = i then -1 else 0 : ℤ) : ℝ) * v j
        - (if i.val = 0 then x2 else 0) = 0 := by sorry

end IDPDilation
