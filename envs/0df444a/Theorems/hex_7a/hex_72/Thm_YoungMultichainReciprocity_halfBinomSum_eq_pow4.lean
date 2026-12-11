-- Prove2me | Theorems.hex_7a.hex_72.Thm_YoungMultichainReciprocity_halfBinomSum_eq_pow4
-- name    : YoungMultichainReciprocity.halfBinomSum_eq_pow4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:44:18.035533+00:00
-- url     : https://prove2.me/theorems/7a722d71-993c-5065-ad3a-1c45e7594a2b
-- title:
--   Half Binom Sum eq pow4: Theorem 1.1 (Exact Half-Binomial Sum Identity for all m >= 1):
-- statement:
--   Theorem 1.1 (Exact Half-Binomial Sum Identity for all m >= 1):
--       sum_{j=0}^{m-1} C(m - 1 + j, j) * 2^(m - 1 - j) = 4^(m - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YoungMultichainReciprocity.halfBinomSum_eq_pow4` from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L195-L232

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.halfBinomSum_eq_pow4 : ∀ m : Nat, 1 ≤ m → halfBinomSum m = 4 ^ (m - 1) := by sorry
