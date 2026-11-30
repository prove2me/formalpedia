-- Prove2me | Theorems.hex_4f.hex_b4.Thm_FranklKupavskii2022_EMC_emcMax_one_le
-- name    : FranklKupavskii2022.EMC.emcMax_one_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:27.952434+00:00
-- url     : https://prove2.me/theorems/4fb4e46a-8baa-54cd-b9c3-318370553d16
-- title:
--   $m(n,1,s)\le s$
-- statement:
--   For all integers $n$ and $s$,
--   $$m(n,1,s)\le s .$$
--
--   Distinct singletons are pairwise disjoint, so a family of $1$-subsets with matching number at most $s$ has at most $s$ members. Together with the lower bound this gives the Erdős Matching Conjecture for $k=1$, the base case of the induction on $k$.
--
--   **Formalization Note.** $m(n,1,s)$ is `emcMax n 1 s`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Sect. 1, p. 2 (the EMC is trivial for k = 1)

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

namespace FranklKupavskii2022.EMC

theorem emcMax_one_le (n s : ℕ) : emcMax n 1 s ≤ s := by sorry

end FranklKupavskii2022.EMC
