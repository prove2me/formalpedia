-- Prove2me | Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4
-- name    : EFXMultigraph.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:10.891834+00:00
-- url     : https://prove2.me/theorems/c17c71f1-761d-50c9-b74f-0fd5c20e03cf
-- title:
--   Lemma 5.4 — conclusions of a dumping phase that follows the general structure
-- statement:
--   Lemma 5.4 (arXiv:2606.18665v1, p. 15). If $X$ satisfies the dumping properties (Definition 5.1) and the dumping phase follows the general structure (Definition 5.3), then after the dumping: (1) $X'_p\succeq_pX_p$ for every $p$; (2) an agent resented in $X$ is not strongly envied in $X'$; (3) for every $p\to q$ in $X$, $q$ does not envy $p$ in $X'$; (4) for every support pair $(s,t)$ used, nobody envies $s$ and $s$ strongly envies nobody.
--
--   Differences from the source:
--   - reading: Definition 5.3's verbal rules ('we select one of the partitions', 'p ← B', 'p ←* B', 'the remaining unit bundles are assigned to distinct non-resented agents') → the relation DumpingStructure: X' is a complete allocation; p ← B and p ←* B both mean X'_p ∩ E_{p,q} = B; rule 4 is 'every agent holds nothing or one bundle of the chosen partition of E_{i,j}, and goods unallocated in X go to non-resented agents'; reason: this is the content of Definition 5.3 used in the proof (pp. 39–40); the dumping phase allocates every remaining good
-- source:
--   arXiv:2606.18665v1, Lemma 5.4, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 5.4 (arXiv:2606.18665v1, p. 15). If `X` satisfies the dumping properties
(Definition 5.1) and the dumping phase `X ↦ X'` follows the general structure of Definition 5.3
(with the set `used` of support pairs it uses), then after the dumping:
1. `X'_p ⪰_p X_p` for every agent `p`;
2. an agent `q` resented in `X` is not strongly envied by any agent in `X'`;
3. for every resent `p → q` in `X`, `q` does not envy `p` in `X'`;
4. for every support pair `(s, t)` used, no one envies `s` and `s` does not strongly envy anyone. -/
theorem lemma_5_4 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (X' : Alloc n m) (used : Finset (Fin n × Fin n))
    (hX : DumpingProperties U X) (hdump : DumpingStructure U X X' used) :
    (∀ p, I.v p (X p) ≤ I.v p (X' p)) ∧
    (∀ q, IsResented U X q → ∀ i, i ≠ q → ¬ StronglyEnvies I.v X' i q) ∧
    (∀ p q, Resents U X p q → ¬ Envies I.v X' q p) ∧
    (∀ st ∈ used, (∀ i, i ≠ st.1 → ¬ Envies I.v X' i st.1) ∧
      ∀ j, j ≠ st.1 → ¬ StronglyEnvies I.v X' st.1 j) := by sorry

end EFXMultigraph
