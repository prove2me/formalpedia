-- Prove2me | Theorems.hex_ae.hex_c4.Thm_MFInterchange_lemma_C_6
-- name    : MFInterchange.lemma_C_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:59.003358+00:00
-- url     : https://prove2.me/theorems/aec4407c-2c4c-5910-9eed-556d9973adb4
-- title:
--   Lemma C.6 — for $k\ge2$ the critical point $(a,\dots,a,b,\dots,b)$ of $F_\beta$ is unstable and not a local maximum
-- statement:
--   Let $d\ge3$, $2\le k\le d-1$, $a>b>0$ with $ka+(d-k)b=1$ and $\beta=\log(a/b)/(a-b)$ (the critical-point equations (C.42)–(C.45)), and $x=(a,\dots,a,b,\dots,b)$ ($k$ copies of $a$). Then: (a) $x$ is a critical point: $\sum_i(\beta x_i-\log x_i)v_i=0$ for all $v$ with $\sum_iv_i=0$; (b) the Hessian form $v\mapsto\sum_i(\beta-1/x_i)v_i^2$ is positive at some $v$ with $\sum_iv_i=0$ (not negative semidefinite on the tangent space); (c) $x$ is not a local maximizer of $F_\beta$ on $\Delta^\downarrow_d$; (d) nor on the full simplex $\Delta_d$.
--
--   Differences from the source:
--   - reading: "x is an unstable critical point … It cannot be a local maximum" → critical point (gradient orthogonal to the tangent space), Hessian not NSD on the tangent space, and not a local maximizer on Δ↓_d nor on Δ_d; the critical-point hypotheses (C.43)–(C.45) are binders; reason: the lemma's context on p. 28 defines x by (C.43)–(C.45); "unstable" is the Hessian statement of the proof (C.46)–(C.49)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma C.6, p. 28

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma C.6** (arXiv:2610.01987v2, p. 28). For `k ≥ 2`, the interior critical point
`x = (a,…,a, b,…,b)` (`k` copies of `a > b > 0`, `ka + (d−k)b = 1`, `β = log(a/b)/(a−b)`, (C.43)–(C.45))
is an unstable critical point of `F_β`: its Hessian `diag(β − 1/x_i)` is not negative semidefinite
on `∑ v_i = 0`, and `x` is not a local maximum. -/
theorem lemma_C_6 (d k : ℕ) (hd : 3 ≤ d) (hk : 2 ≤ k) (hkd : k < d) (a b β : ℝ) (hb : 0 < b)
    (hab : b < a) (hsum : (k : ℝ) * a + ((d : ℝ) - k) * b = 1)
    (hβ : β = Real.log (a / b) / (a - b)) :
    (∀ v : Fin d → ℝ, ∑ i : Fin d, v i = 0 →
      ∑ i : Fin d, (β * (if (i : ℕ) < k then a else b) - Real.log (if (i : ℕ) < k then a else b)) * v i = 0) ∧
    (∃ v : Fin d → ℝ, ∑ i : Fin d, v i = 0 ∧
      0 < ∑ i : Fin d, (β - 1 / (if (i : ℕ) < k then a else b)) * v i ^ 2) ∧
    ¬ IsLocalMaxOn (Fβ β) (orderedSimplex d) (fun i : Fin d => if (i : ℕ) < k then a else b) ∧
    ¬ IsLocalMaxOn (Fβ β) (simplex d) (fun i : Fin d => if (i : ℕ) < k then a else b) := by sorry

end MFInterchange
