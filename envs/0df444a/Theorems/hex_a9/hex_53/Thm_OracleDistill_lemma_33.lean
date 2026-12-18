-- Prove2me | Theorems.hex_a9.hex_53.Thm_OracleDistill_lemma_33
-- name    : OracleDistill.lemma_33
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:23.539753+00:00
-- url     : https://prove2.me/theorems/a953e188-acea-52b1-8da0-658b0052d86f
-- title:
--   Lemma 33 — hypercontractive mass bound for low-degree polynomials under Bin(n,1/2)
-- statement:
--   (Hypercontractive mass bound; arXiv:2609.31596v1, Lemma 33, p. 75). Let `f : {0, …, n} → ℝ` be any polynomial of degree at most `d`, normalized so that `∑_{w=0}^n π(w) f(w)² = 1`. Then for any subset `S ⊆ {0, …, n}`, `∑_{w∈S} π(w) f(w)² ≤ 2^d (∑_{w∈S} π(w))^{1/3}` (E30).
--
--   Differences from the source:
--   - encoding: f : {0,…,n} → ℝ a polynomial of degree at most d → f : Polynomial ℝ with natDegree ≤ d, evaluated at w; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 33, p. 75

import Mathlib
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 33** (Hypercontractive mass bound; arXiv:2609.31596v1, Lemma 33, p. 75). Let
`f : {0, …, n} → ℝ` be any polynomial of degree at most `d`, normalized so that
`∑_{w=0}^n π(w) f(w)² = 1`. Then for any subset `S ⊆ {0, …, n}`,
`∑_{w∈S} π(w) f(w)² ≤ 2^d (∑_{w∈S} π(w))^{1/3}` (E30). -/
theorem lemma_33 (n d : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ d)
    (hnorm : ∑ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 = 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n + 1)) :
    ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2 ≤
      (2 : ℝ) ^ d * (∑ w ∈ S, piBin n w) ^ ((1 : ℝ) / 3) := by sorry

end OracleDistill
