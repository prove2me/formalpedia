-- Prove2me | Theorems.hex_b0.hex_ba.Thm_FullHolant_Supplement_proposition_F_A_1_affine_support_count
-- name    : FullHolant.Supplement.proposition_F_A_1_affine_support_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:09.001109+00:00
-- url     : https://prove2.me/theorems/b0bab51f-d11a-51e6-81d1-9889363774b4
-- title:
--   Proposition F.A.1(iii) — the matching-type affine supports $a+L_\pi$ in $\mathbb F_2^6$ number $32+240+120=392$, each of one parity
-- statement:
--   For a partition $\pi$ of the six variables $\{0,\dots,5\}$ into blocks of even size, let
--   $$L_\pi = \operatorname{span}_{\mathbb F_2}\{\mathbf 1_C : C \in \pi\} \subseteq \mathbb F_2^6,$$
--   where $\mathbf 1_C$ is the indicator vector of the block $C$. The even partitions have types $(6)$, $(4+2)$ and $(2+2+2)$: one, fifteen and fifteen partitions respectively.
--
--   1. Every vector of every $L_\pi$ has even Hamming weight. Hence each coset $a + L_\pi$ is a support of a single parity.
--   2. Over all $a \in \mathbb F_2^6$, the number of distinct subsets of $\mathbb F_2^6$ of the form $a + L_\pi$ is
--      - $32$ for type $(6)$,
--      - $240$ for type $(4+2)$,
--      - $120$ for type $(2+2+2)$,
--
--      and over all even partitions together it is
--   $$32 + 240 + 120 = 392 .$$
--
--   These are the affine supports in the classification of Proposition F.A.1(iii). Together with the empty support and the $480$ supports in the orbit of $S_\star$, they make up the $873$ supports allowed for arity-six signatures in the odd-dihedral case of order three. In particular, cosets coming from different partitions or different translates never coincide.
--
--   **Formalization Note.** Vectors of $\mathbb F_2^6$ are numbers below $64$ with xor as addition. Partitions are explicit lists of blocks. A subset $S \subseteq \mathbb F_2^6$ is encoded as the 64-bit mask $\sum_{x \in S} 2^x$, so distinct subsets are distinct numbers. All claims are finite computations checked by `decide +kernel`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Proposition F.A.1(iii) ('They are the empty support, the 392 distinct cosets, a + L_π, L_π = span_F2{1_C : C ∈ π}, where a ∈ F_2^6 and π is a partition of the six variables into even blocks ... The distinct affine supports occur in the respective numbers 32, 240, 120 for partition types (6), (4+2), and (2+2+2) ... Every nonempty support in the classification has one parity'), p.F-72 (PDF p.90).

import Mathlib

namespace FullHolant.Supplement

theorem proposition_F_A_1_affine_support_count :
    let bm : List ℕ → ℕ := fun B => (B.map (fun i => 2 ^ i)).sum
    let parts6 : List (List (List ℕ)) := [[[0, 1, 2, 3, 4, 5]]]
    let parts42 : List (List (List ℕ)) :=
      ((List.range 6).sublists.filter (fun B => B.length = 2)).map
        (fun B => [B, (List.range 6).filter (fun i => i ∉ B)])
    let parts222 : List (List (List ℕ)) :=
      [[[0,1],[2,3],[4,5]], [[0,1],[2,4],[3,5]], [[0,1],[2,5],[3,4]],
       [[0,2],[1,3],[4,5]], [[0,2],[1,4],[3,5]], [[0,2],[1,5],[3,4]],
       [[0,3],[1,2],[4,5]], [[0,3],[1,4],[2,5]], [[0,3],[1,5],[2,4]],
       [[0,4],[1,2],[3,5]], [[0,4],[1,3],[2,5]], [[0,4],[1,5],[2,3]],
       [[0,5],[1,2],[3,4]], [[0,5],[1,3],[2,4]], [[0,5],[1,4],[2,3]]]
    let span : List (List ℕ) → List ℕ := fun bl =>
      (bl.sublists.map (fun c => (c.map bm).foldl (fun x y => x ^^^ y) 0)).dedup
    let cosets : List (List ℕ) → List ℕ := fun bl =>
      (List.range 64).map (fun a => ((span bl).map (fun l => 2 ^ (a ^^^ l))).sum)
    let distinct : List (List (List ℕ)) → ℕ := fun ps => (ps.flatMap cosets).dedup.length
    parts42.length = 15 ∧ parts222.length = 15 ∧
    (∀ bl ∈ parts6 ++ parts42 ++ parts222,
        (bl.flatten).Perm (List.range 6) ∧ (∀ B ∈ bl, B.length % 2 = 0) ∧
        ∀ l ∈ span bl, ((List.range 6).filter (fun i => l.testBit i)).length % 2 = 0) ∧
    distinct parts6 = 32 ∧ distinct parts42 = 240 ∧ distinct parts222 = 120 ∧
    distinct (parts6 ++ parts42 ++ parts222) = 392 := by sorry

end FullHolant.Supplement
