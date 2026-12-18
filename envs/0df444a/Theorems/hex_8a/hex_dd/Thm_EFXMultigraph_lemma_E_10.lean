-- Prove2me | Theorems.hex_8a.hex_dd.Thm_EFXMultigraph_lemma_E_10
-- name    : EFXMultigraph.lemma_E_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:06.716704+00:00
-- url     : https://prove2.me/theorems/8add229a-548c-5771-836e-12b5f7fa0331
-- title:
--   Lemma E.10 — main case D with more than four agents admits a complete EFX allocation
-- statement:
--   Lemma E.10 (arXiv:2606.18665v1, p. 52). If $X$ is in main case D and the number of agents is greater than 4, we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
-- source:
--   arXiv:2606.18665v1, Lemma E.10, p. 52 (PDF 52)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.10 (arXiv:2606.18665v1, p. 52). If an allocation `X` is in main case D and the number of
agents is greater than 4, we can construct a complete EFX allocation. -/
theorem lemma_E_10 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X) (hn : 4 < n) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
