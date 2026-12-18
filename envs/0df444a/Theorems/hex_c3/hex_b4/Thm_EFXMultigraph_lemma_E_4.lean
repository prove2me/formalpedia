-- Prove2me | Theorems.hex_c3.hex_b4.Thm_EFXMultigraph_lemma_E_4
-- name    : EFXMultigraph.lemma_E_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:45.763738+00:00
-- url     : https://prove2.me/theorems/c3b413a5-a703-531d-afc8-53667725d63c
-- title:
--   Lemma E.4 — a single resent tree spanning all agents admits a complete EFX allocation
-- statement:
--   Lemma E.4 (arXiv:2606.18665v1, p. 47). Suppose $X$ is simple height-one with only one resent tree and no vertex outside it ($\ell=0$). Then we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - encoding: only one resent tree and no vertex outside it → some agent p resents every other agent; reason: in a height-one allocation a tree spanning all agents is a star rooted at p
--   - generalization: Appendix E standing assumption (p. 46: "Throughout this section, we have an allocation X in main case D"; the proof of E.4 uses "X is not in main case B") → X is only assumed simple height-one with a single resent tree spanning all agents; reason: Lean covers more allocations; every allocation the source has in mind (X in main case D, or the dual allocation after Update D to which the proof of Lemma E.5 applies E.4) is simple height-one with such a tree, so the Lean statement specializes to the source claim
-- source:
--   arXiv:2606.18665v1, Lemma E.4, p. 47 (PDF 47)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.4 (arXiv:2606.18665v1, p. 47). Suppose `X` is simple height-one with only one resent tree
and no vertex outside it (`ℓ = 0`): some agent `p` resents every other agent. Then we can construct
a complete EFX allocation. -/
theorem lemma_E_4 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (htree : ∃ p, ∀ x, x ≠ p → Resents U X p x) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
