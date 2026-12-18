-- Prove2me | Theorems.hex_7b.hex_cf.Thm_StratMisrep_optimal_cif_binds_lo
-- name    : StratMisrep.optimal_cif_binds_lo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:21:35.360797+00:00
-- url     : https://prove2.me/theorems/7bcf8aab-911b-51b8-b31d-70b959e1f417
-- title:
--   Optimal contests exhaust supply: (ĉIF) binds at $\underline\theta$
-- statement:
--   **Feasibility binds at the lowest type in an optimal contest** (arXiv:2603.04173v1, Section A.4, proof of Theorem 1, p. 28: "If $\theta^{(j)}=\underline\theta$, then (ĉIF) also binds at $\underline\theta$, since otherwise we could increase the allocation and utility for a sufficiently small region above type $\underline\theta$").
--
--   Let $(Q,U)$ be an optimal solution of $(\hat P_\alpha)$ for $n>k\ge1$, $\eta>0$, $\alpha\in(0,1)$. Then the cumulative feasibility constraint binds at the lowest type:
--
--   $$\int_{\underline\theta}^{\bar\theta}Q(t)\,dF(t)=\int_{\underline\theta}^{\bar\theta}Q_E(t)\,dF(t).$$
--
--   In words, an optimal contest allocates the full expected supply $k/n$ per agent. This is used to show that a no-effort interval starting at $\underline\theta$ satisfies the mass-balance condition of the no-effort region.
--
--   **Formalization Note** The integrals are `cumAlloc D Q D.lo` and `cumAlloc D (QE D n k) D.lo`, i.e. integrals over $[\underline\theta,\bar\theta]$ against the type distribution.
-- source:
--   Li--Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section A.4, proof of Theorem 1, p. 28

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep
theorem optimal_cif_binds_lo (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    cumAlloc D Q D.lo = cumAlloc D (QE D n k) D.lo := by sorry
end StratMisrep
