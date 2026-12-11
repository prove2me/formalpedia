-- Prove2me | Theorems.hex_63.hex_80.Thm_Casey2026_prop2_bpi
-- name    : Casey2026.prop2_bpi
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:01.759458+00:00
-- url     : https://prove2.me/theorems/6380a8da-d4cd-53d6-8a89-e61c92a07582
-- title:
--   Proposition 2: a BPI witness gives a swap gaining $n/k^2$
-- statement:
--   For $k\ge1$, $|W|=k$ and $c^+\notin W$ with $\sum_{i\in N_{c^+}}1/(s_i+1)\ge n/k$, some $c^-\in W$ has $\mathrm{PAV}(W\cup\{c^+\}\setminus\{c^-\})\ge\mathrm{PAV}(W)+n/k^2$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Proposition 2, second claim

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem prop2_bpi {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hcp : cp ∉ W)
    (hviol : quota E ≤ ∑ i ∈ approversIn E Finset.univ cp, (1 : ℚ) / (sat E W i + 1)) :
    ∃ cm ∈ W, PAV E W + (Fintype.card V : ℚ) / (E.k : ℚ) ^ 2 ≤ PAV E ((insert cp W).erase cm) := by sorry

end Casey2026
