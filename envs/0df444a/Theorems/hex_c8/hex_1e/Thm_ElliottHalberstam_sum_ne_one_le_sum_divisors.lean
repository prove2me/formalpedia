-- Prove2me | Theorems.hex_c8.hex_1e.Thm_ElliottHalberstam_sum_ne_one_le_sum_divisors
-- name    : ElliottHalberstam.sum_ne_one_le_sum_divisors
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:46:03.814318+00:00
-- url     : https://prove2.me/theorems/c81ee0ac-d79f-5a81-be14-ca5440557045
-- title:
--   Grouping non-principal characters by conductor
-- statement:
--   Let $q \ge 1$ and let $G$ be a non-negative function on pairs (level $d$, character mod $d$). Then
--   $$\sum_{\chi \ne \chi_0 \bmod q} G(\chi^*) \le \sum_{\substack{d \mid q\\ d \ge 2}}\ \mathop{{\sum}^{*}}\limits_{\chi' \bmod d} G(\chi'),$$
--   where $\chi^*$ is the primitive character inducing $\chi$ (with its conductor as level, `primitivePair`) and $\sum^*$ runs over primitive characters modulo $d$.
--
--   _Role:_ passes from all characters modulo $q$ to primitive characters of conductor dividing $q$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Conductor.lean#L43-L59

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_ne_one_le_sum_divisors {q : ℕ} [NeZero q] (G : CharPair → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), G (primitivePair χ) ≤
      ∑ d ∈ q.divisors with 2 ≤ d,
        ∑ χ' : DirichletCharacter ℂ d with χ'.IsPrimitive, G ⟨d, χ'⟩ := by sorry
