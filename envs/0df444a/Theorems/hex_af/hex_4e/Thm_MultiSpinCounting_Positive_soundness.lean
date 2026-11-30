-- Prove2me | Theorems.hex_af.hex_4e.Thm_MultiSpinCounting_Positive_soundness
-- name    : MultiSpinCounting.Positive.soundness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:31:47.311137+00:00
-- url     : https://prove2.me/theorems/af4e7c6e-4e9a-4573-8e6b-10ad2c236547
-- title:
--   Fact 4.2 — soundness and well-definedness of the polytopes
-- statement:
--   This is Fact 4.2 of the source without its encoding-length clause.
--
--   Let $\Phi$ be an instance with positive rational interactions and external fields, let $v$ be an active vertex, let $P\ge 3$ be the rounding length and $t\ge0$ the recursion depth, and let $\mathcal P_t(\Phi,v)\subseteq\mathbb R^q$ be the rational polytope of Definition 4.1 (constraints (4.1)-(4.4), or the exact point when $v$ is isolated). Then:
--
--   1. $\mathcal P_t(\Phi,v)$ is nonempty and compact, every point of it has strictly positive coordinates, and its Hilbert diameter $\max_{x,y}d_H(x,y)$ is finite and attained;
--   2. if $t=s+1$, then for every pair of distinct spins $a,b$ and every neighbour $v_i$ of $v$, the child polytope $T=\mathcal P_s(\Phi^v_{i,a,b},v_i)$ is nonempty and compact, the denominator $\sum_c A_{(v,v_i)}(b,c)z_c$ is positive on $T$, and the linear-fractional function
--   $$
--   z\mapsto\frac{\sum_{c}A_{(v,v_i)}(a,c)z_c}{\sum_{c}A_{(v,v_i)}(b,c)z_c}
--   $$
--   attains a positive minimum and a maximum on $T$;
--   3. the true marginal vector $\bigl(\mu_\Phi(v\leftarrow c)\bigr)_{c\in[q]}$ belongs to $\mathcal P_t(\Phi,v)$.
--
--   The third clause is the certification property of the algorithm: every computed polytope encloses the true marginal, so lower bounds read off the polytope are lower bounds on the marginal.
-- source:
--   Li and Yang, STOC 2027 submission #268, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/268.pdf, p. 14, Fact 4.2 (first two assertions; Definition 4.1)

import Mathlib
import Definitions.hex_d6.hex_f1.Def_MultiSpinCounting_Positive_Polytopes

namespace MultiSpinCounting.Positive

/-- Fact 4.2 (p. 14) without the encoding-length clause: the polytopes are well defined, the
extrema used at the next depth exist, and the true marginal vector lies in `P_t(Φ, v)`. -/
theorem soundness {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (P t : ℕ) (hP : 3 ≤ P) (v : Fin n) (hv : v ∈ Φ.active) :
    PolyWellDefined (polytope P t Φ v) ∧
    (match t with | 0 => True | s+1 => ExtremaWellDefined P s Φ v) ∧
    (fun a => marginal (realInstance Φ) v a) ∈ polytope P t Φ v := by sorry

end MultiSpinCounting.Positive
