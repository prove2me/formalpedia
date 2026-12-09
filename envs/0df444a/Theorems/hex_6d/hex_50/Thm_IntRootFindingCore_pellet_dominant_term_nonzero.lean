-- Prove2me | Theorems.hex_6d.hex_50.Thm_IntRootFindingCore_pellet_dominant_term_nonzero
-- name    : IntRootFindingCore.pellet_dominant_term_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:50.489992+00:00
-- url     : https://prove2.me/theorems/6d50070d-a554-5ceb-94a0-fd7daa5b392c
-- title:
--   Pellet dominant term nonzero: Theorem 4 (Universal Pellet Dominant-Term Root Exclusion):
-- statement:
--   Theorem 4 (Universal Pellet Dominant-Term Root Exclusion):
--       For ANY leading term L and tail sum T in Int, if iabs T < iabs L, then L + T != 0!
--       (Directly certifying Pellet's test: whenever the k-th term strictly dominates the sum
--       of absolute values of all remaining terms, no root can occur at that radius!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntRootFindingCore.pellet_dominant_term_nonzero` from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L142-L152

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.pellet_dominant_term_nonzero (L T : Int) (hdom : iabs T < iabs L) :
    L + T ≠ 0 := by sorry
