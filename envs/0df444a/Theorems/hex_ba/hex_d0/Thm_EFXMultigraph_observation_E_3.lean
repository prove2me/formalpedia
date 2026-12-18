-- Prove2me | Theorems.hex_ba.hex_d0.Thm_EFXMultigraph_observation_E_3
-- name    : EFXMultigraph.observation_E_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:27.034729+00:00
-- url     : https://prove2.me/theorems/bad0af11-c264-574c-bb99-ce421fc65947
-- title:
--   Observation E.3 — Update D gives a simple height-one allocation in which only q_k resents and q_k weak most-resents p
-- statement:
--   Observation E.3 (arXiv:2606.18665v1, p. 46). After Update D (root $p$ resenting $q_1,\dots,q_k$, other agents $r_1,\dots,r_\ell$): (1) $\hat X$ is simple height-one; (2) no agent $t\ne q_k$ resents anyone; (3) $q_k$ weak most-resents $p$; (4) $q_1,\dots,q_k$ are non-resented.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
-- source:
--   arXiv:2606.18665v1, Observation E.3, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation E.3 (arXiv:2606.18665v1, p. 46). Let `X` be simple height-one with root `p`
resenting `q_1, …, q_k` and non-resented agents `r_1, …, r_ℓ` (Definition E.2). After Update D,
1. the resulting allocation `X̂` is simple height-one; 2. no agent `t ≠ q_k` resents anyone;
3. `q_k` weak most-resents `p`; 4. agents `q_1, …, q_k` are non-resented. -/
theorem observation_E_3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r)
    (Xhat : Alloc n m) (hD : UpdateDResult U X p (q (Fin.last d)) Xhat) :
    IsSimpleHeightOne U Xhat ∧ (∀ t, t ≠ q (Fin.last d) → ∀ y, ¬ Resents U Xhat t y) ∧
    WeakMostResents U Xhat (q (Fin.last d)) p ∧ ∀ i, ¬ IsResented U Xhat (q i) := by sorry

end EFXMultigraph
