-- Prove2me | Theorems.hex_9f.hex_ae.Thm_FullHolant_Supplement_lemma_F_6_17_block_contraction
-- name    : FullHolant.Supplement.lemma_F_6_17_block_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:31:43.886298+00:00
-- url     : https://prove2.me/theorems/9faef256-502e-5945-b919-c3e556cc4b84
-- title:
--   Lemma F.6.17 (block contraction formulas) — contracting even-block factors with $K^{\pm}(s)$
-- statement:
--   These are the explicit contraction formulas for the even-block factors of the class $P_N$, from the proof of Lemma F.6.17 (Closure of $P_N$ under contractions).
--
--   A block factor on a variable set $C$ with offset $a\in\mathbb F_2^C$ and ratio $r$ is the tensor
--   $$g_C=\delta_{a}+r\,\delta_{\bar a},$$
--   where $\delta_a$ is the indicator of the string $a$ and $\bar a$ is its bitwise complement. Contraction of two variables $i,j$ against a $2\times2$ kernel $K$ sums $K_{b_ib_j}$ times the tensor over the two contracted bits $b_i,b_j$. The kernels of Equation (F.17) are
--   $$K^+(s)=D(-s)=\begin{pmatrix}1&0\\0&-s\end{pmatrix},\qquad K^-(s)=D(-s)X=\begin{pmatrix}0&1\\-s&0\end{pmatrix},\qquad s\ne0,$$
--   and $K^{\xi}$ denotes $K^+$ for $\xi=0$ and $K^-$ for $\xi=1$; the nonzero entries of $K^\xi$ are at $b_i\oplus b_j=\xi$.
--
--   1. **Same block.** Let $C=C'\sqcup\{i,j\}$ with offset $(a',a_i,a_j)$. Contracting $i,j$ with $K^\xi$ gives zero if $a_i\oplus a_j\ne\xi$. Otherwise it gives the block factor on $C'$
--   $$\lambda\bigl(\delta_{a'}+r'\,\delta_{\bar a'}\bigr),\qquad (\lambda,r')=\begin{cases}(1,\,-sr)&a_i=0,\\(-s,\,-r/s)&a_i=1.\end{cases}$$
--   2. **Different blocks.** Let $C=C'\sqcup\{i\}$ carry offset $(a',a_i)$ and ratio $r\ne0$, and let $D=D'\sqcup\{j\}$ carry offset $(b',a_j)$ and ratio $r_D\ne0$. Contracting $i$ with $j$ in $g_C\otimes g_D$ against $K^\xi$ gives, for some $c\ne0$, an offset $b''\in\{b',\bar b'\}$ and signs $e,f\in\{\pm1\}$, the single merged block factor on $C'\sqcup D'$
--   $$c\bigl(\delta_{(a',b'')}+\rho\,\delta_{(\bar a',\bar b'')}\bigr),\qquad \rho=-s^{e}\,r\,r_D^{f}.$$
--
--   In the paper, these formulas show that contraction keeps a tensor in $P_N$. Within a block the ratio changes to $-sr_C$ or $-r_C/s$. Two different blocks merge into $(C\setminus\{i\})\sqcup(D\setminus\{j\})$ with ratio $-s^{\pm1}r_C\,r_D^{\pm1}$, after complementing one residual offset when needed.
--
--   **Formalization Note.** The residual block variables are strings `Fin m → Bool` and `Fin n → Bool`, and the contracted bits are summed over `Bool`, with bit $0$ as `false`. The kernel $K^\xi$ is written as `if (bi ^^ bj) = ξ then (if bi then -s else 1) else 0`, which is $K^+(s)$ for $\xi=0$ and $K^-(s)$ for $\xi=1$. The cases $m=0$ or $n=0$, where a block closes to a scalar, are included.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.17 ('If the variables lie in the same block C, the kernel with the wrong xor gives zero ... its new block ratio is -s r_C or -r_C/s ... If the variables lie in distinct blocks C, D, the kernel affinely identifies their two block variables. After complementing one residual offset when needed, replace those blocks by (C\{i}) u (D\{j}). Its ratio is one of -s^{+-1} r_C^{+-1} r_D^{+-1}'), p.F-41 (PDF p.59); definition of P_N in Section F.6.5.1, p.F-40; kernels from Equation (F.17), p.F-37.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_17_block_contraction {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) (ai aj : Bool)
    (r rD s : ℂ) (hs : s ≠ 0) (hr : r ≠ 0) (hrD : rD ≠ 0) :
    -- same block, phase kernel K⁺(s) = D(-s)
    (∀ y : Fin m → Bool,
      ∑ bi : Bool, ∑ bj : Bool, (if bi = bj then (if bi then -s else 1) else 0) *
        ((if y = a ∧ bi = ai ∧ bj = aj then 1 else 0) +
          r * (if y = (fun u => !a u) ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then
        (if ai then -s else 1) * ((if y = a then 1 else 0) +
          (if ai then -r / s else -s * r) * (if y = (fun u => !a u) then 1 else 0))
      else 0) ∧
    -- same block, reflection kernel K⁻(s) = D(-s) X
    (∀ y : Fin m → Bool,
      ∑ bi : Bool, ∑ bj : Bool, (if bi = bj then 0 else (if bi then -s else 1)) *
        ((if y = a ∧ bi = ai ∧ bj = aj then 1 else 0) +
          r * (if y = (fun u => !a u) ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then 0
      else
        (if ai then -s else 1) * ((if y = a then 1 else 0) +
          (if ai then -r / s else -s * r) * (if y = (fun u => !a u) then 1 else 0))) ∧
    -- two different blocks, either kernel: one merged block
    (∀ ξ : Bool, ∃ (c ρ : ℂ) (b' : Fin n → Bool), c ≠ 0 ∧
      (b' = b ∨ b' = fun u => !b u) ∧
      (∃ e f : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ρ = -(s ^ e) * r * rD ^ f) ∧
      ∀ (y : Fin m → Bool) (z : Fin n → Bool),
        ∑ bi : Bool, ∑ bj : Bool,
          (if (bi ^^ bj) = ξ then (if bi then -s else 1) else 0) *
            (((if y = a ∧ bi = ai then 1 else 0) +
                r * (if y = (fun u => !a u) ∧ bi = !ai then 1 else 0)) *
              ((if z = b ∧ bj = aj then 1 else 0) +
                rD * (if z = (fun u => !b u) ∧ bj = !aj then 1 else 0))) =
        c * ((if y = a ∧ z = b' then 1 else 0) +
          ρ * (if y = (fun u => !a u) ∧ z = (fun u => !b' u) then 1 else 0))) := by sorry

end FullHolant.Supplement
