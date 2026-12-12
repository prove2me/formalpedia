-- Prove2me | Theorems.hex_7d.hex_c3.Thm_PvsNP_WitnessGeneration_output_count_by_first_use_actions
-- name    : PvsNP.WitnessGeneration.output_count_by_first_use_actions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T08:19:40.071376+00:00
-- url     : https://prove2.me/theorems/7dc3b666-3d55-5b6d-8559-a4a2a5418db6
-- title:
--   Counting distinct machine outputs by the first use of each transition
-- statement:
--   For an index $i$ write $b(i)$ for its binary digits in increasing order of significance, with the final digit removed and the empty list at zero. Let $D_i$ be the universal machine decoded from $b(i)$, whether or not that bit string is a canonical description. Fix an arbitrary finite list of natural input symbols $v$, and let $U(I,v,t)$ consist of the distinct output lists after $t$ steps of all $D_i$ on $v$ with $i<I$. Include runs which have not halted.
--
--   Prove the following uniform bound. For every positive integer $q$ there exists $N$ such that, for all $I\ge N$, every input $v$ and every time $t$,
--   $$|U(I,v,t)|^{8q}\le I^{q+1}.$$
--   The bound concerns the output on one input at a time. No restriction is placed on the work tapes or on $t$.
--
--   Derive a consequence for the two-index enumeration. Write $[x]$ for the frame encoding each bit $a$ by $1a$ and appending a terminal zero. There exists one $72$-bit word $x$ such that for every positive integer $q$ and every natural number $k$ there are budgets $B,T$ with the following property.
--
--   Put $w=[x]1^B$ and $n=|w|+2$. Valid answers are the words $y$ of length at most $B$ for which the verifier decoded from the first frame of $x$ halts on $[x]y$ within $B$ steps with output just the symbol one. Give each valid word its one-based rank $r(y)$ in increasing order of $2^{|y|}+\sum_{j<|y|}y_j2^j$. Simulate all $D_i$ on $[w]b(j)$ for $T$ steps with $i,j<T$. Keep halted outputs and convert each output symbol to the bit recording whether it equals one. Then
--   $$ n^k<T,\qquad r(y)^{8q}\le T^{9q+1} $$
--   for some valid $y$ absent from the sample.
-- source:
--   Original first-use trace bound for https://prove2.me/theorems/aa0c0856-d458-5a2c-b621-d981b115db19 . The framing conventions and compact verifier come from https://prove2.me/theorems/847d4cb5-b4d4-5336-bda0-7251493b8bd0 . Recording first-use actions in place of a complete transition table gives a uniform pointwise bound and improves the upper rank exponent from 5/4 to 9/8, each with arbitrarily small positive slack. This leaves the requested exponent 176/175 open.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.output_count_by_first_use_actions :
    (∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ I ≥ N, ∀ (v : List ℕ) (t : ℕ),
      let all := (Finset.range I).image (fun i => (simulate (decodeDesc i.bits.dropLast) v t).1)
      all.card^(8*q) ≤ I^(q+1)) ∧
    (∃ x : List Bool, x.length = 72 ∧ ∀ q k : ℕ, 0 < q → ∃ B T : ℕ,
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let key := fun z : List Bool => z.foldr (fun b m => b.toNat + 2*m) (1:ℕ)
      (w.length+2)^k < T ∧ ∃ y ∈ answers, y ∉ outputs ∧
        (answers.filter (fun z => key z ≤ key y)).card^(8*q) ≤ T^(9*q+1)) := by sorry
