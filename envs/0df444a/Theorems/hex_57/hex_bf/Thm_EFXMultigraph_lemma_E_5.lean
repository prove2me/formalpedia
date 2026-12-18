-- Prove2me | Theorems.hex_57.hex_bf.Thm_EFXMultigraph_lemma_E_5
-- name    : EFXMultigraph.lemma_E_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:31.038012+00:00
-- url     : https://prove2.me/theorems/57bf854d-80a9-5b98-b41c-3b5ec672c10a
-- title:
--   Lemma E.5 — main case D: complete EFX, or X_r = a_{r,q_k} for non-resented r ≠ p and after Update D q resents r_1, …, r_ℓ, p
-- statement:
--   Lemma E.5 (arXiv:2606.18665v1, p. 48). Given an allocation in main case D, either we can construct a complete EFX allocation, or $X_r=a_{r,q_k}$ for every non-resented agent $r\ne p$ and, after Update D, $q$ resents all of $r_1,\dots,r_\ell,p$.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma E.5, p. 48 (PDF 48)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.5 (arXiv:2606.18665v1, p. 48). Given an allocation in main case D (notation of
Appendix E), either we can construct a complete EFX allocation, or `X_r = a_{r,q_k}` for every
non-resented agent `r ≠ p` and, moreover, after Update D agent `q = q_k` resents all the agents
`r_1, …, r_ℓ, p`. -/
theorem lemma_E_5 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    ((∀ x, ¬ IsResented U X x → x ≠ p → X x = U.a x (q (Fin.last d))) ∧
      ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
        (∀ j, Resents U Xhat (q (Fin.last d)) (r j)) ∧ Resents U Xhat (q (Fin.last d)) p) := by sorry

end EFXMultigraph
