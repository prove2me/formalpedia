-- Prove2me | Theorems.hex_87.hex_66.Thm_DynApproxIdx_Main_balanced_refinement_correct
-- name    : DynApproxIdx.Main.balanced_refinement_correct
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:33.519396+00:00
-- url     : https://prove2.me/theorems/87660f05-637e-5fc3-885f-e213923e60b3
-- title:
--   Correctness and output size of the two-phase interval refinement
-- statement:
--   For a monotone interval oracle with singleton weight zero, let $(I,v)$ be the actual output of the deterministic two-phase refinement on $[0,m)$. Suppose $0<k<m$, $\lambda>0$, and every interval weight lies between zero and $\lambda$. Then $I$ partitions $[0,m)$, its weights decrease weakly, and the first $k+1$ entries all have weight $v$. Its length $t$ satisfies
--
--   $$k<t\le 5k\lambda.$$
--
--   This specifies the computed output of the reference algorithm, including the stopping weight.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, Lemma 6.1 and Claim 6.2, pp. 22–23 (PDF pp. 24–25). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement

namespace DynApproxIdx.Main

open BalancedRefinement

theorem balanced_refinement_correct (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) :
    let out := (BalancedRefinement.run k m lam f).1
    IsBMRDOutput k m f out.1 out.2 ∧ out.1.length ≤ 5*k*lam := by sorry

end DynApproxIdx.Main
