-- Prove2me | Theorems.hex_58.hex_8f.Thm_CyclicForrelation_Even_Supplement_odd_answers_factor
-- name    : CyclicForrelation.Even.Supplement.odd_answers_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:57.197537+00:00
-- url     : https://prove2.me/theorems/588f29bf-d533-5920-8568-1f0d916cbe56
-- title:
--   Odd-lift answers are computed from even-instance answers
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. The odd lift of Construction 2 (proof of Theorem 8) takes the even tuple $g_1,\dots,g_{2m}$ of Construction 2 with final oracle $g_{2m}(y)=B(y)\prod_jA_j(y+t_j)$, multiplies $g_1$ and $g_{2m}$ by $Q$, and appends $f_{2m+1}=Q\chi_\eta$. For every query list $L$ to the $2m+1$ oracles there are a list $L'$ of queries to the $2m$ even oracles with $|L'|\le|L|$ and a fixed map $h$ on answer lists such that, for all $t$, $A$, $B$,
--   $$\text{answers of }f\text{ on }L=h\big(\text{answers of }g\text{ on }L'\big).$$
--
--   Each query to $f_j$ with $j\le2m$ is one query to $g_j$ at the same location followed by multiplication with a known sign, and $f_{2m+1}$ is known; so the simulation is nonadaptive and does not increase the number of queries.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 15, proof of Theorem 8 (simulation of queries to $f_j$ by queries to $g_j$).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Simulation step in the proof of Theorem 8: each query to the odd lift at a position j < 2m is
one query to the even instance at the same location followed by a known sign, and the last oracle
is known. Hence the answers of the odd instance on L are a fixed function of the answers of the
even instance on a list L' that is no longer than L. -/
theorem odd_answers_factor (n m : ℕ) (L : List (Fin (2 * m + 1) × Cube n)) :
    ∃ (L' : List (Fin (2 * m) × Cube n)) (h : List Bool → List Bool), L'.length ≤ L.length ∧
      ∀ (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool),
        L.map (fun p => oddPlantedTuple t A B p.1 p.2) =
          h (L'.map (fun p => plantedTuple t A B p.1 p.2)) := by sorry

end CyclicForrelation.Even.Supplement
