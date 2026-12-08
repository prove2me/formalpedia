-- Prove2me | Theorems.hex_90.hex_7c.Thm_Prove2MeCKSMacdonald_base_counterexample
-- name    : Prove2MeCKSMacdonald.base_counterexample
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:28.138018+00:00
-- url     : https://prove2.me/theorems/907cb37c-fb87-5c2c-9485-4c1db9788d0f
-- title:
--   Exact nonmembership at the two rational parameters
-- statement:
--   At q=1/10 and t=9/10, take the degree-six stable monic Macdonald family and specialize to three variables. The normalized difference at partitions (4,2) and (4,1,1) does not belong to the real Muirhead semiring. [Original source](https://arxiv.org/html/2509.19649v2#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-macdonald/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-macdonald/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ChenKhareSahiOrthogonality.lean)
-- source:
--   Chen, Khare and Sahi, Majorization via positivity of Jack and Macdonald polynomial differences, Conjecture 5, equation (5.7), https://arxiv.org/html/2509.19649v2#S5

import Definitions.hex_53.hex_59.Def_Prove2MeCKSMacdonald

open Prove2MeCKSMacdonald

open scoped BigOperators

theorem Prove2MeCKSMacdonald.base_counterexample :
    ∃ F : FunctionFamily 6,
      HallFamily 6 6 (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x)) [4,2] [4,1,1] := by sorry
