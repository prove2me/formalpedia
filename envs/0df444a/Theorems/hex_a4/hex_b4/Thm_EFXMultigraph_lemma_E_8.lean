-- Prove2me | Theorems.hex_a4.hex_b4.Thm_EFXMultigraph_lemma_E_8
-- name    : EFXMultigraph.lemma_E_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:08.792824+00:00
-- url     : https://prove2.me/theorems/a4b4a53f-e261-5378-a6bc-b027ae5d7df6
-- title:
--   Lemma E.8 — main case D: complete EFX, or the strict r_1 inequality
-- statement:
--   Lemma E.8 (arXiv:2606.18665v1, p. 51). Given an allocation in main case D, either we can construct a complete EFX allocation, or $a_{r_1,q}\cup b_{p,r_1}\cup\bigcup_{i\in[d]}b_{q_i,r_1}\succ_{r_1}b_{q,r_1}\cup a_{r_1,p}\cup\bigcup_{i\in[d]}a_{r_1,q_i}$.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
--   - encoding: r_1 (the paper assumes ℓ ≥ 1 from p. 48 on) → hypothesis 0 < l and r_1 = r ⟨0, hl⟩; reason: nondegeneracy: the statement mentions r_1, which exists only when ℓ ≥ 1
-- source:
--   arXiv:2606.18665v1, Lemma E.8, p. 51 (PDF 51)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.8 (arXiv:2606.18665v1, p. 51). Given an allocation in main case D (notation of
Appendix E, `ℓ ≥ 1`), either we can construct a complete EFX allocation, or
`a_{r_1,q} ∪ b_{p,r_1} ∪ ⋃_{i∈[d]} b_{q_i,r_1} ≻_{r_1} b_{q,r_1} ∪ a_{r_1,p} ∪ ⋃_{i∈[d]} a_{r_1,q_i}`. -/
theorem lemma_E_8 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) (hl : 0 < l) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    I.v (r ⟨0, hl⟩) (U.b (q (Fin.last d)) (r ⟨0, hl⟩) ∪ U.a (r ⟨0, hl⟩) p ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a (r ⟨0, hl⟩) (q i.castSucc))) <
      I.v (r ⟨0, hl⟩) (U.a (r ⟨0, hl⟩) (q (Fin.last d)) ∪ U.b p (r ⟨0, hl⟩) ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) (r ⟨0, hl⟩))) := by sorry

end EFXMultigraph
