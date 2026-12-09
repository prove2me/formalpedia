-- Prove2me | Theorems.hex_92.hex_e8.Thm_WoodallTropicalFarkas_chainEdgeSlack_zero_ring
-- name    : WoodallTropicalFarkas.chainEdgeSlack_zero_ring
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:55.702805+00:00
-- url     : https://prove2.me/theorems/92e80564-4215-54e7-9f30-f0265cd61d57
-- title:
--   Chain Edge Slack zero ring: Theorem 17: Chain edge slack vanishes on diagonal (i = j) and cyclic shift (j = i + 1 mod tau)
-- statement:
--   Theorem 17: Chain edge slack vanishes on diagonal (i = j) and cyclic shift (j = i + 1 mod tau).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.chainEdgeSlack_zero_ring` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L340-L348

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.chainEdgeSlack_zero_ring (tau i : Int) (htau : tau >= 2) :
    chainEdgeSlack tau i i = 0 /\ chainEdgeSlack tau i (i + 1) = 0 /\
    chainEdgeSlack tau (tau - 1) 0 = 0 := by sorry
