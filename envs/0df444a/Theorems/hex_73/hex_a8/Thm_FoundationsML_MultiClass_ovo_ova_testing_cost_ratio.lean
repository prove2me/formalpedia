-- Prove2me | Theorems.hex_73.hex_a8.Thm_FoundationsML_MultiClass_ovo_ova_testing_cost_ratio
-- name    : FoundationsML.MultiClass.ovo_ova_testing_cost_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:35:02.103537+00:00
-- url     : https://prove2.me/theorems/73a8436e-22e2-4b50-af1f-0919240cf483
-- title:
--   OVO vs. OVA testing cost: ratio $(k-1)/2$ (Table 9.1)
-- statement:
--   This compares the testing costs of one-versus-one and one-versus-all (Table 9.1).
--
--   Let $k\ge2$ be the number of classes and $c_t>0$ the cost of evaluating a single binary classifier. OVA evaluates $k$ classifiers, at cost $k\,c_t$. OVO evaluates one classifier per pair $l<l'$, that is $\binom k2$ classifiers, at cost $\binom k2c_t$. Then
--   $$
--   \binom k2\,c_t=\frac{k-1}{2}\cdot k\,c_t ,
--   $$
--   and in particular $\binom k2c_t\neq(k-1)\cdot k\,c_t$.
--
--   Thus at test time OVO requires $(k-1)/2$ times as many classifier evaluations as OVA, which is consistent with the $O(k^2c_t)$ versus $O(kc_t)$ entries of Table 9.1. The sentence on pp. 230–231 that this is "$(k-1)$ times more than OVA" overstates the ratio by a factor of $2$.
--
--   **Formalization Note** The number of OVO classifiers is the number of pairs $(l,l')\in[k]^2$ with $l<l'$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.2, Table 9.1 and the sentence "at test time, OVO requires k(k-1)/2 classifier evaluations, which is (k-1) times more than OVA", pp. 230-231

import Mathlib

namespace FoundationsML.MultiClass

theorem ovo_ova_testing_cost_ratio (k : ℕ) (hk : 2 ≤ k) (ct : ℝ) (hct : 0 < ct) :
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) * ct =
      (((k : ℝ) - 1) / 2) * ((k : ℝ) * ct) ∧
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) * ct ≠
      ((k : ℝ) - 1) * ((k : ℝ) * ct) := by sorry

end FoundationsML.MultiClass
