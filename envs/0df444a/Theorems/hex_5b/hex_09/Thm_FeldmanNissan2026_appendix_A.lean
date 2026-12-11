-- Prove2me | Theorems.hex_5b.hex_09.Thm_FeldmanNissan2026_appendix_A
-- name    : FeldmanNissan2026.appendix_A
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:48:21.327004+00:00
-- url     : https://prove2.me/theorems/5b09aabc-eeb1-551b-aaee-6eb1530bbbab
-- title:
--   Appendix A: exact no-regret fails
-- statement:
--   For one agent valuing six goods at $1,4,4,6,6,6$ and three agents, $\{1,4,4\}$ and $\{6\}$ are not EPMMS-feasible, but after removing $\{1,4,4\}$ the singleton $\{6\}$ is EPMMS-feasible for two agents on the goods $6,6,6$.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Appendix A (example of Feldman, Fiat, Nissan and Ponitka, Lemma A.6)

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem appendix_A :
    ¬ IsFeasible vAppA 3 1 {0, 1, 2} ∧ ¬ IsFeasible vAppA 3 1 {3} ∧
      IsFeasible (![6, 6, 6] : Fin 3 → ℝ) 2 1 {0} := by sorry

end FeldmanNissan2026
