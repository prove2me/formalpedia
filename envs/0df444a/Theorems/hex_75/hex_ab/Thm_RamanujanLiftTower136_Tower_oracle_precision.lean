-- Prove2me | Theorems.hex_75.hex_ab.Thm_RamanujanLiftTower136_Tower_oracle_precision
-- name    : RamanujanLiftTower136.Tower.oracle_precision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:23.666642+00:00
-- url     : https://prove2.me/theorems/75abf4e2-ac74-5cf0-b148-4c69928bed96
-- title:
--   (7.6): $\varphi_g(t)\bmod 2^k$ depends only on $g$ mod $2^{k+1}$ (i.e. $b/2$ mod $2^k$) and $t$ mod $2^k$
-- statement:
--   This is the precision bookkeeping behind the local adjacency oracle (7.6): to output a neighbor modulo $2^k$, it suffices to know the matrix modulo $2^{k+1}$ and the vertex modulo $2^k$.
--
--   **Setting.** Let $g=\begin{pmatrix}a&2B\\c&e\end{pmatrix}$ and $g'=\begin{pmatrix}a'&2B'\\c'&e'\end{pmatrix}$ have entries $a,B,c,e,a',B',c',e'\in\mathbb Z_2$ and odd determinants. Their fractional-linear maps are
--   $$\varphi_g(t)=\frac{at+B}{2ct+e}.$$
--
--   **Statement.** Suppose
--   $$a\equiv a',\quad B\equiv B',\quad c\equiv c',\quad e\equiv e'\pmod{2^k},$$
--   equivalently $g\equiv g'$ modulo $2^{k+1}$ in the upper-right entry ($2B\equiv2B'\pmod{2^{k+1}}$) and modulo $2^k$ elsewhere. Then for $t\equiv t'\pmod{2^k}$,
--   $$\varphi_g(t)\equiv\varphi_{g'}(t')\pmod{2^k}.$$
--
--   This justifies step 2 of the oracle: compute $g_j$ modulo $2^{k+1}$, so that $b_j/2$ is known modulo $2^k$. It also justifies the paper's remark that a lift query at precision $k=n+1$ needs matrix entries modulo $2^{n+2}$. The neighbor of a vertex modulo $2^n$ depends only on that vertex.
--
--   **Formalization Note** `phi` is the platform's map; the hypotheses spell out the entry pattern and odd determinant.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.2, equation (7.6): 'Compute the selected matrix g_j modulo 2^{k+1}, and evaluate u = (a_j t + b_j/2)(2c_j t + e_j)^{-1} (mod 2^k) ... Here b_j is represented by its even residue modulo 2^{k+1}, so b_j/2 is well-defined modulo 2^k ... In particular, a lift query needs matrix entries modulo 2^{n+2}, not merely modulo 2^{n+1}.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem oracle_precision :
    ∀ (g g' : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E A' B' C' E' : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      g' 0 0 = A' → g' 0 1 = 2 * B' → g' 1 0 = C' → g' 1 1 = E' →
      IsUnit (A' * E' - 2 * B' * C') →
      ∀ k : ℕ, (2 : ℤ_[2]) ^ k ∣ A - A' → (2 : ℤ_[2]) ^ k ∣ B - B' →
        (2 : ℤ_[2]) ^ k ∣ C - C' → (2 : ℤ_[2]) ^ k ∣ E - E' →
        ∀ t t' : ℤ_[2], (2 : ℤ_[2]) ^ k ∣ t - t' → (2 : ℤ_[2]) ^ k ∣ phi g t - phi g' t' := by sorry
end RamanujanLiftTower136.Tower
