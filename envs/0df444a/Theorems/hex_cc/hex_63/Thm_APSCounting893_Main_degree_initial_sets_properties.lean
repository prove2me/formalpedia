-- Prove2me | Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
-- name    : APSCounting893.Main.degree_initial_sets_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:18:47.219746+00:00
-- url     : https://prove2.me/theorems/cc635483-ae58-5945-9449-a7832403be11
-- title:
--   Degree-sized disjoint initial intervals and selected roots
-- statement:
--   For nonnegative integer degrees $d_i$, set
--   $$e_i=\sum_{j<i}d_j,\qquad A_i=\{e_i+1,\ldots,e_i+d_i\}\subset\mathbb Q.$$
--   Then $|A_i|=d_i$, and the sets $A_i$ are pairwise disjoint. Every selected root $e_i+k+1$ with $0\le k<d_i$ belongs to $A_i$. If $i<n$, its integer value satisfies
--   $$e_i+k+1\le e_n.$$
--   For positive $d_i$, the finite image indexed by $d_i-1+1$ gives the same interval.
--
--   These facts validate the canonical degree-block initial sets and the global selected-root bound used by the uniform initial-root and inverse-Jacobian computation. Zero degrees give empty blocks and do not affect disjointness.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, the cumulative offsets e_i defined before Lemma 5.2, printed p. 33 (PDF p. 35), and the selected integers e_i+c_i and disjoint factor blocks used in Lemmas 5.2–5.4, printed pp. 33–35 (PDF pp. 35–37). https://arxiv.org/pdf/2602.17904. This verifies the degree-block indexing used in the initial homotopy data for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.degree_initial_sets_properties (d : ℕ → ℕ) :
    (∀ i,(degreeInitialSet d i).card=d i) ∧
    (∀ i j,i≠j → Disjoint (degreeInitialSet d i) (degreeInitialSet d j)) ∧
    (∀ i (k : Fin (d i)),((degreeOffset d i+k.val+1 : ℕ) : ℚ)∈degreeInitialSet d i) ∧
    (∀ n i,i < n → ∀ k : Fin (d i),degreeOffset d i+k.val+1 ≤ degreeOffset d n) ∧
    ∀ i,0 < d i →
      degreeInitialSet d i=Finset.univ.image (fun t : Fin (d i-1+1)=>((degreeOffset d i+t.val+1 : ℕ) : ℚ)) := by sorry
