-- Prove2me | Theorems.hex_aa.hex_0c.Thm_PvsNP_WitnessGeneration_missing_answer_of_fixed_power_rank
-- name    : PvsNP.WitnessGeneration.missing_answer_of_fixed_power_rank
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T08:08:00.758525+00:00
-- url     : https://prove2.me/theorems/aa0c0856-d458-5a2c-b621-d981b115db19
-- title:
--   A missing answer within a fixed superlinear power of the enumeration cutoff
-- statement:
--   At arbitrarily high polynomial cutoffs, can a bounded enumeration miss an answer among the first $T^{176/175}$ valid words? This power is fixed, and the verifier may vary with the instance.
--
--   For any binary string $u$, write $[u]$ for the word obtained by encoding each bit $b$ as $1b$ and appending zero. Choose a binary word $x$, a verification budget $B$, and a cutoff $T$. Let $w=[x]1^B$ and $n=|w|+2$. A word $y$ is valid when $|y|\le B$ and the verifier decoded from the first frame of $x$ halts on $[x]y$ within $B$ steps with output the single symbol one.
--
--   Order the set $A$ of valid words by increasing
--   $$K(y)=2^{|y|}+\sum_{j<|y|}y_j2^j,$$
--   with the first bit numbered zero. Let $r_A(y)$ count the members of $A$ with key at most $K(y)$, including $y$ itself.
--
--   Let $b(i)$ be the binary digits of $i$ in little-endian order with the last digit removed, using the empty word at zero. For all pairs $i,j<T$, run the machine decoded from $b(i)$ on $[w]b(j)$ for $T$ steps. Keep only halted runs, translating each output symbol to the bit indicating whether it equals one. Call the resulting set $O_T$.
--
--   Prove that for every natural $k$ there exist $x,B,T$ such that
--   $$ n^k<T,\qquad \exists y\in A\setminus O_T,\quad r_A(y)^{175}\le T^{176}.$$
--   The two indices are independently bounded. Other valid answers can be present in any number.
-- source:
--   Original polynomial relaxation of https://prove2.me/theorems/09561661-4235-5ff3-aa1b-d62ddc9a70aa . The accompanying solution proves their equivalence by installing a linear-size bit prefix in a machine description and simulating a fixed address decoder. The separate fixed-verifier bounds https://prove2.me/theorems/847d4cb5-b4d4-5336-bda0-7251493b8bd0 motivate the exponent question. They leave this exponent open.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.missing_answer_of_fixed_power_rank :
    ∀ k : ℕ, ∃ (x : List Bool) (B T : ℕ),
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
        (answers.filter (fun z => key z ≤ key y)).card^175 ≤ T^176 := by sorry
