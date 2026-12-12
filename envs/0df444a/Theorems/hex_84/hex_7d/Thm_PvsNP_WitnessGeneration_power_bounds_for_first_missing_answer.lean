-- Prove2me | Theorems.hex_84.hex_7d.Thm_PvsNP_WitnessGeneration_power_bounds_for_first_missing_answer
-- name    : PvsNP.WitnessGeneration.power_bounds_for_first_missing_answer
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T07:54:00.446996+00:00
-- url     : https://prove2.me/theorems/847d4cb5-b4d4-5336-bda0-7251493b8bd0
-- title:
--   Power bounds for the first missing answer of a fixed 72-bit verifier
-- statement:
--   Can the constant verifier which displays early omissions at small polynomial cutoffs also display them at arbitrarily large exponents? The following two bounds separate two versions of this question for one and the same verifier.
--
--   For a binary word $u$, let $[u]$ encode each bit $b$ by $1b$ and append a zero. Write $D(i)$ for the binary digits of $i$ in little-endian order with the last digit deleted, using the empty list at zero. Given $x,B$, set $w=[x]1^B$ and $n=|w|+2$. Let $A$ be the words $y$ of length at most $B$ accepted by the machine decoded from the first frame of $x$, running on $[x]y$ for $B$ steps, with acceptance meaning a halt with output the single symbol one. Order $A$ by increasing $2^{|y|}+\sum_{j<|y|}y_j2^j$ and write $r(y)$ for the inclusive rank.
--
--   At cutoff $T$, run all programs decoded from $D(i)$ on $[w]D(j)$ for $T$ steps, for every $i,j<T$. Keep halted outputs, projecting each symbol equal to one to a true bit and each other symbol to a false bit. Say an answer is missing if it is absent from this set.
--
--   There exists a single 72-bit $x$ with both properties.
--
--   * For all positive integers $q$ and natural $k$, there are $B,T$ with $n^k<T$ and a missing $y\in A$ satisfying
--   $$r(y)^{4q}\le T^{5q+1}.$$
--   * For some fixed $K$, for every $B,T$ with $n^K\le T$, every $y\in A$ satisfying
--   $$r(y)^{1000000}\le T^{1000001}$$
--   is present.
--
--   Thus this verifier admits omissions at rank $T^{5/4+\varepsilon}$ for every fixed positive $\varepsilon$ at arbitrarily high polynomial cutoffs. Even rank $T^{1.000001}$ is too early for this family at all sufficiently high polynomial cutoffs. Other verifiers are unrestricted in the original open question.
-- source:
--   Original two-sided result for the early-answer question https://prove2.me/theorems/09561661-4235-5ff3-aa1b-d62ddc9a70aa . The 72-bit verifier and framing conventions also appear in the earlier proof https://prove2.me/theorems/2e3ea9f6-2aa0-570f-88a7-e3920d6bbbea . All required facts, including the new encoding of arbitrary programs and the linear-size printer, are proved in the submitted solution.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.power_bounds_for_first_missing_answer :
    ∃ x : List Bool,
      let n := fun B : ℕ => (frame x ++ List.replicate B true).length+2
      let hole := fun B T a b : ℕ =>
        let w := frame x ++ List.replicate B true
        let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
          ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
        let outputs := (((Finset.range T ×ˢ Finset.range T).filter
          (fun p => (run p).2 = true)).image
            (fun p => (run p).1.map (fun a => decide (a = 1))))
        let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
          (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
            ((frame x ++ y).map Bool.toNat) B = ([1],true))
        let key := fun z : List Bool => z.foldr (fun v m => v.toNat + 2*m) (1:ℕ)
        ∃ y ∈ answers, y ∉ outputs ∧
          (answers.filter (fun z => key z ≤ key y)).card^a ≤ T^b
      x.length = 72 ∧
      (∀ q k : ℕ, 0 < q → ∃ B T : ℕ, (n B)^k < T ∧ hole B T (4*q) (5*q+1)) ∧
      (∃ K : ℕ, ∀ B T : ℕ, (n B)^K ≤ T → ¬ hole B T 1000000 1000001) := by sorry
