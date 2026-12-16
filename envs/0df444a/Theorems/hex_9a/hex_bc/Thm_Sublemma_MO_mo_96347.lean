-- Prove2me | Theorems.hex_9a.hex_bc.Thm_Sublemma_MO_mo_96347
-- name    : Sublemma.MO.mo_96347
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:16.99999+00:00
-- url     : https://prove2.me/theorems/9abca6db-a72a-5dce-ab82-a06323137023
-- title:
--   Entropy of repeated Bernoulli trials
-- statement:
--   For $0<p<1$, start with the list $[1]$ and at each step concatenate copies of the preceding list scaled by $1-p$ and $p$. After $n$ steps the weights sum to one and their entropy $-\sum_w w\log w$ equals $-n(p\log p+(1-p)\log(1-p))$.
-- source:
--   https://mathoverflow.net/questions/96347

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable def weights (p : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | n+1 => (weights p n).map ((1-p)*·) ++ (weights p n).map (p*·)

noncomputable def entropy : List ℝ → ℝ
  | [] => 0
  | x::xs => -x*Real.log x+entropy xs

namespace Sublemma.MO
theorem mo_96347 : ∀ (p : ℝ) (_hp : 0 < p) (_hp' : p < 1),
    ∀ n : ℕ, (weights p n).sum=1 ∧ entropy (weights p n)=
      (n:ℝ)*(-(p*Real.log p+(1-p)*Real.log (1-p))) := by sorry
end Sublemma.MO
