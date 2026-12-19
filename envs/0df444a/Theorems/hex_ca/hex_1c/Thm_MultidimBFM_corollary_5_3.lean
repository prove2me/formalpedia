-- Prove2me | Theorems.hex_ca.hex_1c.Thm_MultidimBFM_corollary_5_3
-- name    : MultidimBFM.corollary_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:47.657558+00:00
-- url     : https://prove2.me/theorems/ca1ca802-1b39-5667-b545-6ecdd36e16d1
-- title:
--   Corollary 5.3 — 2ndOpt returns value ≥ opt^(2)
-- statement:
--   For every selection rule of step 2 (any minimum-cost $(\hat\imath,\hat S)$ with $\hat S\in S_{\hat\imath}$, ties broken arbitrarily) and every $c\in C$, the set $\hat S$ returned by Mechanism 2ndOpt satisfies $v(\hat S)\ge\mathrm{opt}^{(2)}$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B → 0 ≤ B; reason: nondegeneracy: for B < 0 no set is affordable and the maxima defining opt_i / OPT_Alg range over an empty family
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - encoding: opt^(2), the second-largest opt_i value → optSecond = max over pairs i ≠ j of min(opt_i, opt_j); 0 when k = 1; reason: equal to max_{i ≠ i*} opt_i for every maximizer i*; for k = 1 there is no second value and 0 makes the bound trivially true, as the paper notes (OPT_Bench = 0 there)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Corollary 5.3, p. 24, PDF 25

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

namespace MultidimBFM

/-- **Corollary 5.3** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Corollary 5.3, p. 24, PDF 25). The set `Ŝ` returned by Mechanism
2ndOpt satisfies `v(Ŝ) ≥ opt^(2)`.

**Formalization Note.** For every selection rule of step 2 as printed: `(î, Ŝ)` with `Ŝ ∈ S_î` of
minimum cost over `⋃_i S_i`, ties broken in any way. The value claim concerns the output set only, so
it needs neither the `∅`-preference nor the payment repair of `IsSecondOptSel` (used for Theorem 5.2's
budget feasibility); every rule of that repair is covered here. `opt^(2)` is the second-largest
`opt_i` (`optSecond`, `0` when `k = 1`). -/
theorem corollary_5_3 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (B : ℝ) (hB : 0 ≤ B) (sel : Profile n k → Fin k × Finset (Fin n))
    (hsel : ∀ c, InClass C c → InSecondOptFamily owner v B c (sel c).1 (sel c).2 ∧
      ∀ i S, InSecondOptFamily owner v B c i S → totalCost owner c (sel c).2 ≤ totalCost owner c S)
    (c : Profile n k) (hc : InClass C c) :
    optSecond owner v B c ≤ v (sel c).2 := by sorry

end MultidimBFM
