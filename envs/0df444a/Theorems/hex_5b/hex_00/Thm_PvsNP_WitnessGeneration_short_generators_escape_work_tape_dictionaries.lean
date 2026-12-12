-- Prove2me | Theorems.hex_5b.hex_00.Thm_PvsNP_WitnessGeneration_short_generators_escape_work_tape_dictionaries
-- name    : PvsNP.WitnessGeneration.short_generators_escape_work_tape_dictionaries
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T06:03:51.010106+00:00
-- url     : https://prove2.me/theorems/5b007b81-99fb-52ec-8a19-753661f4177e
-- title:
--   A space lower bound for short two-way programs generating unique witnesses
-- statement:
--   Can a short two-way program generate witnesses using a small list of possible work-tape contents? The following restriction of the bounded generation question has a negative answer, even with unlimited time.
--
--   Write $[x]$ for the frame encoding each bit $b$ as $1b$ and appending a terminal $0$. There are a fixed native verifier $d$ and a positive integer $C$ with the following property. Choose any dictionary $D$, not necessarily computable, assigning a list of work tapes to each tuple $(M,a,n,q,p,j)$ of generator description, binary advice, input size parameter, current control state, input head position and natural number index. Fix arbitrary natural numbers $k,N$.
--
--   There are a binary word $x$ starting with the framed description of $d$ and a natural number $B$. Put $w=[x]1^B$ and $n=|w|+2$. We have $n\ge N$, and there is exactly one word $y$ of length at most $B$ such that $d$ on $[x]y$ halts within $B$ steps with the single output symbol $1$.
--
--   Whenever a native machine $M$ on $[w]a$ halts after at most $t$ steps with this answer, and its total encoded description and advice length $s$ satisfies
--   $$
--   s< k\lfloor\log_2 n\rfloor \quad\text{or}\quad s^C\le n,
--   $$
--   there must be some time $i<t$ when its actual work tapes differ from $D(M,a,n,q_i,p_i,j)$ for **every** $j$ with $j^C<n$. Here $q_i,p_i$ are its actual control state and input position at that time.
--
--   In particular even unrestricted running time cannot help a two-way input machine with zero work tapes, by choosing the dictionary constantly equal to the empty list of tapes. This does not exclude unrestricted polynomial-time machines with larger work space.
-- source:
--   Original supporting result for the restricted-generator case of https://prove2.me/theorems/37bd4490-9c3f-5b5b-b726-20961720df3f . Local proof PvsNP.GapUltra.dictionary_gap. It reuses verifier compilation from Prove2Me submission 52388355-74ee-40e0-9970-7f63eb117543. No assumption about the open theorem is used.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.short_generators_escape_work_tape_dictionaries :
    ∃ (d : Desc) (C : ℕ), 0 < C ∧ ∀ (dict : Desc → List Bool → ℕ → Option ℕ → ℕ → ℕ → List Tape) (k N : ℕ),
    ∃ (x : List Bool) (B : ℕ),
      let w := frame x ++ List.replicate B true
      let n := w.length + 2
      let accepts := fun y : List Bool =>
        y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true)
      frame (eDesc d) <+: x ∧ N ≤ n ∧ (∃! y, accepts y) ∧
      ∀ y, accepts y → ∀ (M : Desc) (a : List Bool) (t : ℕ),
        ((eDesc M).length + a.length < k*n.log2 ∨
          ((eDesc M).length + a.length)^C ≤ n) →
        simulate M ((frame w ++ a).map Bool.toNat) t = (y.map Bool.toNat,true) →
        ∃ i < t, let c := ((stepOut M ((frame w ++ a).map Bool.toNat))^[i] (init M, [])).1
                 ∀ j : ℕ, j^C < n → dict M a n c.state c.inputPos j ≠ c.workTapes := by sorry
