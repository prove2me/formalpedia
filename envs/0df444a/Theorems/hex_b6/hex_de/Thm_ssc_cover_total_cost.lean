-- Prove2me | Theorems.hex_b6.hex_de.Thm_ssc_cover_total_cost
-- name    : ssc_cover_total_cost
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:40.716295+00:00
-- url     : https://prove2.me/theorems/b6dea5f6-eed2-5a0c-a03b-61466b0dffd2
-- title:
--   Total set cover exponent including enumeration and input costs
-- statement:
--   With the sparsification bounds on d and k times ell in Section 4.3, the enumeration time plus the total sparse-instance solving time, including an arbitrary fixed power of the real encoded input length, has the exponent of Theorem 1.1.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.3, total running time, p. 10

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_cover_total_cost {n m k : ℕ} (hn : 2≤n) (hk : 0<k) (sets : Fin m → Finset (Fin n))
    (distinct : Function.Injective sets) (small : ∀ i, (sets i).card≤k) (ell p : ℕ)
    (d c : ℝ) (d1 : 1≤d) (nonneg : 0≤c) (range : Ssc.epsilon k n≤1/3)
    (width : ((k*ell:ℕ):ℝ) ≤ Ssc.epsilon k n*n) (budget : d≤(12/Ssc.epsilon k n)^k) :
    ((2:ℝ)^(k*ell) * d^(2*ell) + d^ell*(12/Ssc.epsilon k n)^(c*(Ssc.epsilon k n*n))) *
      (((Ssc.encodeCover k sets).length+2:ℕ):ℝ)^p ≤
        (2:ℝ)^((11+5*c+160*((p:ℝ)+1))*Ssc.coverExponent k n) := by sorry
