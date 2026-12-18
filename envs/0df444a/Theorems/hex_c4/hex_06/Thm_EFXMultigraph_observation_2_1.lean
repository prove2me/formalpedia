-- Prove2me | Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
-- name    : EFXMultigraph.observation_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:51.999063+00:00
-- url     : https://prove2.me/theorems/c406e028-ae2e-547c-bbc7-96a339ce25bb
-- title:
--   Observation 2.1 — cancelable preferences add over disjoint pairs: S ⪯ T, Q ⪯ R ⇒ S ∪ Q ⪯ T ∪ R
-- statement:
--   Observation 2.1 (arXiv:2606.18665v1, p. 7). If agent $i$ has a cancelable valuation and $S\preceq_iT$, $Q\preceq_iR$ with $(S\cup T)\cap(Q\cup R)=\emptyset$, then $S\cup Q\preceq_iT\cup R$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Observation 2.1, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation 2.1 (arXiv:2606.18665v1, p. 7). If agent `i` has a cancelable valuation function
and `S ⪯_i T`, `Q ⪯_i R` with `(S ∪ T) ∩ (Q ∪ R) = ∅`, then `S ∪ Q ⪯_i T ∪ R`. -/
theorem observation_2_1 {n m : ℕ} (F : FairDivisionInstance n m) (i : Fin n)
    (hi : IsCancelable (F.v i)) (S T Q R : Finset (Fin m))
    (hST : F.v i S ≤ F.v i T) (hQR : F.v i Q ≤ F.v i R) (hdisj : Disjoint (S ∪ T) (Q ∪ R)) :
    F.v i (S ∪ Q) ≤ F.v i (T ∪ R) := by sorry

end EFXMultigraph
