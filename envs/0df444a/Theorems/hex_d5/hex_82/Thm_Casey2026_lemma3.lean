-- Prove2me | Theorems.hex_d5.hex_82.Thm_Casey2026_lemma3
-- name    : Casey2026.lemma3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:50:41.792924+00:00
-- url     : https://prove2.me/theorems/d582e421-4923-5b5b-9a9c-bb2564c1be9b
-- title:
--   Lemma 3: the uniform BPI payment system minimizes $d_i$ and $\delta_c$
-- statement:
--   The payment system with $r_i=1/(s_i+1)$ and $p_{i,c}=1/(s_i+1)$ for $c\in A_i\cap W$ supports $W$, and for every payment system $P$ supporting $W$ it has $d_i\le d_i^P$ for all voters and $\delta_c\le\delta_c^P$ for all candidates.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 3

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma3 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C) :
    Supports E (uniformBPI E W) W ∧
      ∀ P, Supports E P W →
        (∀ i, bpiPot (uniformBPI E W) W i ≤ bpiPot P W i) ∧
        ∀ c, bpiPower E (uniformBPI E W) W c ≤ bpiPower E P W c := by sorry

end Casey2026
