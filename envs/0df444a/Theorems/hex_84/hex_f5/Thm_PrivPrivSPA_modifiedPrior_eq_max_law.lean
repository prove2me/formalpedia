-- Prove2me | Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
-- name    : PrivPrivSPA.modifiedPrior_eq_max_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:10.863213+00:00
-- url     : https://prove2.me/theorems/84f53ee2-33d8-56e3-bf73-496d6846c315
-- title:
--   A designated winner’s value has the law of the highest value
-- statement:
--   Fix any bidder $i$ under an exchangeable prior $\lambda$. Under the tie-weighted conditional law designating $i$ as winner, $$\mathcal L(v_i\mid i\text{ designated})=\mathcal L_\lambda(\max_j v_j).$$ Thus the modified scalar priors used in the local coupling have a common mean and the same nondegeneracy as the maximum.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Section 3.2, equations (3)–(4), pp. 17–18; proof of Lemma 3.5, pp. 27–28.

import Theorems.hex_6d.hex_65.Thm_PrivPrivSPA_average_tieWeightedLaw
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.modifiedPrior_eq_max_law {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (i : Fin N) :
    modifiedPrior P i = P.law.map maxv := by sorry
