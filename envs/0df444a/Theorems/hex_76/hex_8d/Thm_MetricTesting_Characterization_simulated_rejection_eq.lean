-- Prove2me | Theorems.hex_76.hex_8d.Thm_MetricTesting_Characterization_simulated_rejection_eq
-- name    : MetricTesting.Characterization.simulated_rejection_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:56:58.336138+00:00
-- url     : https://prove2.me/theorems/768d6d35-e962-5689-968d-2d77a8095679
-- title:
--   The lazy simulation rejects exactly as often as the symmetrized tester
-- statement:
--   This is the equality part of the canonical tester reduction (Lemma 3.2).
--
--   Let $A$ be a one-sided $q$-query $\epsilon$-tester for arrays of order $n$ with values in $\Lambda$, put $r=\max\{k,2q\}$ and assume $n\ge r$. Let $A^{\mathrm{sym}}$ run $A$ on the input relabelled by a uniformly random permutation of $[n]$, and let $C$ choose a uniformly random injection $f:[r]\hookrightarrow[n]$ and lazily simulate $A$, assigning the $i$-th newly touched label of $A$ to $f(i)$. Then for every input $D$
--
--   $$\Pr[C\text{ rejects }D]=\Pr[A^{\mathrm{sym}}\text{ rejects }D].$$
--
--   The identity follows from the lazy permutation coupling (Lemma 3.1), applied for each fixed value of the internal randomness of $A$.
--
--   **Formalization Note** The left side is `simulatedRejection F A q r D`, which averages over injections $f$ the seed probability that the run of `A.rule ω` against the oracle `lazyOracle D f` rejects within $q+1$ steps; the right side is `symmetrizedRejection F A q D`.
-- source:
--   Zihan Tan and Theo Teske, Metric Testing: A Characterization of One-Sided Testability, STOC 2027 submission #385, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/385.pdf, Lemma 3.2 (equality clause) and its proof via Lemma 3.1, printed p.9 / PDF p.10

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization

/-- Lemma 3.2, equality clause (printed p.9 / PDF p.10): the lazy simulation C
rejects with the same probability as the symmetrized tester. -/
theorem simulated_rejection_eq (F : LocalData) (ε : ℝ) (q n : ℕ)
    (hn : max F.k (2*q) ≤ n) (A : RandomTree F.values n)
    (hA : IsTester F ε q A) (D : Array F.values n) :
    simulatedRejection F A q (max F.k (2*q)) D = symmetrizedRejection F A q D := by sorry

end MetricTesting.Characterization
