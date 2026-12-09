-- Prove2me | Theorems.hex_63.hex_53.Thm_WoodallTropicalFarkas_tight_dicut_uncrossing
-- name    : WoodallTropicalFarkas.tight_dicut_uncrossing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:49.7687+00:00
-- url     : https://prove2.me/theorems/63538752-502f-51a8-a6c1-7de3bc12294c
-- title:
--   Tight dicut uncrossing: Theorem 3: Mod-tau uncrossing of two crossing tight dicuts
-- statement:
--   Theorem 3: Mod-tau uncrossing of two crossing tight dicuts.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.tight_dicut_uncrossing` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L46-L55

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.tight_dicut_uncrossing (tau a1 b1 s1 a2 b2 s2 aU bU sU aI bI sI : Int)
    (ha : aU + aI = a1 + a2) (hb : bU + bI = b1 + b2) (hs : sU + sI = s1 + s2)
    (ht1 : dicutSize tau a1 b1 s1 = tau)
    (ht2 : dicutSize tau a2 b2 s2 = tau)
    (hU : dicutSize tau aU bU sU >= tau)
    (hI : dicutSize tau aI bI sI >= tau) :
    dicutSize tau aU bU sU = tau /\ dicutSize tau aI bI sI = tau := by sorry
