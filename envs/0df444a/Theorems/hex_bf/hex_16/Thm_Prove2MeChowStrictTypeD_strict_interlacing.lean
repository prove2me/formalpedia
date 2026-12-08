-- Prove2me | Theorems.hex_bf.hex_16.Thm_Prove2MeChowStrictTypeD_strict_interlacing
-- name    : Prove2MeChowStrictTypeD.strict_interlacing
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:43.606363+00:00
-- url     : https://prove2.me/theorems/bf16bdeb-d472-5f10-ae92-7132fef1f891
-- title:
--   Strict consecutive interlacing from rank three
-- statement:
--   For every rank n≥3, Dₙ and Dₙ₊₁ have n and n+1 ordered distinct real zeros, respectively, with each zero of Dₙ strictly between the corresponding adjacent pair for Dₙ₊₁. [Original source](https://doi.org/10.1016/j.jmaa.2022.126019) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/README.md)
-- source:
--   Chow, §§2 and 5, strict strengthening of the consecutive interlacing question, https://doi.org/10.1016/j.jmaa.2022.126019

import Definitions.hex_c0.hex_c7.Def_Prove2MeChowStrictTypeD

open Prove2MeChowStrictTypeD

open scoped BigOperators

theorem Prove2MeChowStrictTypeD.strict_interlacing (n : ℕ) (_hn : 3 ≤ n) :
    ∃ u : Fin n → ℝ, ∃ v : Fin (n+1) → ℝ,
      StrictMono u ∧ StrictMono v ∧
      (∀ i, (eulerian n).IsRoot (u i)) ∧
      (∀ j, (eulerian (n+1)).IsRoot (v j)) ∧
      ∀ i, v i.castSucc<u i ∧ u i<v i.succ := by sorry
