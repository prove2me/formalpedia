-- Prove2me | Theorems.hex_6c.hex_3d.Thm_ExpSchoolChoice_footnote_10
-- name    : ExpSchoolChoice.footnote_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:29.565168+00:00
-- url     : https://prove2.me/theorems/6c3dae7b-68c8-5a3b-a6d0-69930299c80c
-- title:
--   Footnote 10 — i7's profitable manipulation of EADA
-- statement:
--   In the experimental market (Tables 18–19), if subject $i_7$ reports $s_1\succ s_2\succ s_5\succ s_3\succ s_7\succ s_6\succ s_4$ and everyone else reports truthfully, EADA assigns $i_7$ to $s_1$, his true second-best school; under truthful reports EADA assigns him $s_3$, his true third-best school.
--
--   Differences from the source:
--   - encoding: students i_1…i_n and schools s_1…s_m → Fin n and Fin m with i_k ↦ k−1, s_k ↦ k−1; reason: Lean convention; a relabelling, same instance
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Footnote 10, p. 26

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Footnote 10** (Freer, Klein and Ortega, Experimental School Choice with Parents,
arXiv:2603.24615v1, Footnote 10, p. 26). In the experimental market (Tables 18–19), if subject
`i7` reports `s1 ≻ s2 ≻ s5 ≻ s3 ≻ s7 ≻ s6 ≻ s4` while everyone else reports truthfully, EADA
assigns `i7` to `s1`, his true second-best school, whereas under truthful reports EADA assigns him
`s3`, his true third-best school.

**Formalization Note.** `i7 = 6`, `s1 = 0`, `s3 = 2`; `footnote10Report` is the printed report
and `Function.update marketPref 6 footnote10Report` the profile in which only `i7` deviates.
"Second-best" and "third-best" are the paper's 1-based ranks under `i7`'s true preference. -/
theorem footnote_10 :
    eada marketCap (Function.update marketPref 6 footnote10Report) marketPri 6 = some 0 ∧
    rk (marketPref 6) 0 = 2 ∧
    eada marketCap marketPref marketPri 6 = some 2 ∧
    rk (marketPref 6) 2 = 3 := by sorry

end ExpSchoolChoice
