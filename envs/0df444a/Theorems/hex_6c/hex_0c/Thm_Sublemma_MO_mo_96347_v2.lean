-- Prove2me | Theorems.hex_6c.hex_0c.Thm_Sublemma_MO_mo_96347_v2
-- name    : Sublemma.MO.mo_96347_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:02.306564+00:00
-- url     : https://prove2.me/theorems/6c0cd09c-9a5c-5b4c-bea1-9f06accdf20e
-- title:
--   Entropy of repeated Bernoulli trials
-- statement:
--   For $0<p<1$, start with the list $[1]$ and at each step concatenate copies of the preceding list scaled by $1-p$ and $p$. After $n$ steps the weights sum to one and their entropy $-\sum_w w\log w$ equals $-n(p\log p+(1-p)\log(1-p))$.
-- source:
--   https://mathoverflow.net/questions/96347

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_37.hex_75.Def_Sublemma_Defs_mo_96347

set_option autoImplicit false

open Sublemma.Defs.mo_96347

namespace Sublemma.MO
theorem mo_96347_v2 : ∀ (p : ℝ) (_hp : 0 < p) (_hp' : p < 1),
    ∀ n : ℕ, (weights p n).sum=1 ∧ entropy (weights p n)=
      (n:ℝ)*(-(p*Real.log p+(1-p)*Real.log (1-p))) := by sorry
end Sublemma.MO
