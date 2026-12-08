-- Prove2me | Theorems.hex_c9.hex_d4.Thm_KeylQIT_Capacity_eq_6_5
-- name    : KeylQIT.Capacity.eq_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:56.328122+00:00
-- url     : https://prove2.me/theorems/c9d4e46d-48bc-5524-91b5-971bef3005af
-- title:
--   Equation (6.5) (capacities of ideal channels) — C(Id_{C_f}, M_d) = 0 and C(Id_{C_f}, C_d) = C(Id_{M_f}, M_d) = C(Id_{M_f}, C_d) = log₂ f / log₂ d
-- statement:
--   Let $f\ge1$ and $d\ge2$. The capacities of the ideal channels on the classical algebra $\mathcal C_f$ and on the quantum algebra $\mathcal M_f$ are
--   $$C(\mathrm{Id}_{\mathcal C_f},\mathcal M_d)=0,\qquad C(\mathrm{Id}_{\mathcal C_f},\mathcal C_d)=C(\mathrm{Id}_{\mathcal M_f},\mathcal M_d)=C(\mathrm{Id}_{\mathcal M_f},\mathcal C_d)=\frac{\log_2 f}{\log_2 d}.$$
--   All four equalities are stated.
--
--   Notation (Keyl, Section 6.1): an observable algebra is a unital *-subalgebra $\mathcal A\subset\mathcal B(\mathbb C^d)$; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1) with operator norms; for channels $T:\mathcal A_1\to\mathcal A_2$ and $S:\mathcal B_1\to\mathcal B_2$, $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ (6.2); $c\ge0$ is achievable if $\Delta(T^{\otimes M_j},S^{\otimes N_j})\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (6.3); $C(T,S)\in[0,\infty]$ is the supremum of achievable rates, $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$, $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), with $\mathcal M_d=\mathcal B(\mathbb C^d)$ and $\mathcal C_d=\mathcal C(\{1,\dots,d\})$ the diagonal matrices (6.4).
--
--   Differences from the source:
--   - encoding: log₂ f / log₂ d for the book's C_f, M_d (f ≥ 1, d ≥ 2 implicit) → 1 ≤ f, 2 ≤ d, value ENNReal.ofReal (Real.logb 2 f / Real.logb 2 d); reason: the formula is undefined for f = 0 (log₂ 0) and d = 1 (division by log₂ 1 = 0); for f ≥ 1, d ≥ 2 the ratio is a nonnegative real; same instances otherwise
--   - encoding: C_d = C({1, …, d}) → diagonal matrices in B(ℂ^d) (classicalAlg d); reason: the book identifies elements of C_d with diagonal matrices (p. 89); same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.5) (capacities of ideal channels), p. 79

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped ENNReal NNReal

namespace KeylQIT.Capacity

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.5) (capacities of ideal channels), p. 79:
for `f ≥ 1`, `d ≥ 2`,
`C(Id_{C_f}, M_d) = 0` and
`C(Id_{C_f}, C_d) = C(Id_{M_f}, M_d) = C(Id_{M_f}, C_d) = log₂ f / log₂ d`. -/
theorem eq_6_5 (f d : ℕ) (hf : 1 ≤ f) (hd : 2 ≤ d) :
    capacityAlg (classicalAlg f) (classicalAlg f) LinearMap.id (quantumAlg d) = 0 ∧
    capacityAlg (classicalAlg f) (classicalAlg f) LinearMap.id (classicalAlg d) =
      ENNReal.ofReal (Real.logb 2 f / Real.logb 2 d) ∧
    capacityAlg (quantumAlg f) (quantumAlg f) LinearMap.id (quantumAlg d) =
      ENNReal.ofReal (Real.logb 2 f / Real.logb 2 d) ∧
    capacityAlg (quantumAlg f) (quantumAlg f) LinearMap.id (classicalAlg d) =
      ENNReal.ofReal (Real.logb 2 f / Real.logb 2 d) := by sorry

end KeylQIT.Capacity
