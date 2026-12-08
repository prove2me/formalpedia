-- Prove2me | Theorems.hex_72.hex_41.Thm_Prove2MeCKSMacdonald_all_rectangular_translates
-- name    : Prove2MeCKSMacdonald.all_rectangular_translates
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:42:39.529106+00:00
-- url     : https://prove2.me/theorems/7241dcb7-e4d8-5b19-ad76-7cb7e1c2ba70
-- title:
--   The same obstruction for every common rectangular translate
-- statement:
--   For every natural r, the normalized difference for (r+4,r+2,r) and (r+4,r+1,r+1) at q=1/10 and t=9/10 is outside the Muirhead semiring, using the standard stable family and setting extra variables to zero. [Original source](https://arxiv.org/html/2509.19649v2#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-macdonald/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-macdonald/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ChenKhareSahiOrthogonality.lean)
-- source:
--   Chen, Khare and Sahi, Majorization via positivity of Jack and Macdonald polynomial differences, Conjecture 5, equation (5.7), https://arxiv.org/html/2509.19649v2#S5

import Definitions.hex_53.hex_59.Def_Prove2MeCKSMacdonald

open Prove2MeCKSMacdonald

open scoped BigOperators

theorem Prove2MeCKSMacdonald.all_rectangular_translates (r : ℕ) :
    ∃ F : FunctionFamily (6+3*r),
      HallFamily (6+3*r) (6+3*r) (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x))
        ([r+4,r+2,r].filter (0<·)) [r+4,r+1,r+1] := by sorry
