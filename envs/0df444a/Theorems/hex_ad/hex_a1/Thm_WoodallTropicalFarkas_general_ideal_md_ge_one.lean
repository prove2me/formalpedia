-- Prove2me | Theorems.hex_ad.hex_a1.Thm_WoodallTropicalFarkas_general_ideal_md_ge_one
-- name    : WoodallTropicalFarkas.general_ideal_md_ge_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:43.201659+00:00
-- url     : https://prove2.me/theorems/ada1c3ee-e824-570f-9689-1b30d53ca19d
-- title:
--   General ideal md ge one: Theorem 15h (General Ideal Md(A, B, c) >= 1 Lemma via Private Sinks):
-- statement:
--   Theorem 15h (General Ideal Md(A, B, c) >= 1 Lemma via Private Sinks):
--       For any (A, B) with B_priv = {w in B : N(w) subset A} satisfying |B| - |B_priv| <= e(Abar, B),
--       if B_priv != empty and |A| - |B_priv| + |C_c cap A| >= 1, then Md(A,B,c) >= 1;
--       and if B_priv = empty, |B| <= e(Abar, B) and |A| >= 1 (or e(Abar, B) >= |B| + 1) implies Md(A,B,c) >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.general_ideal_md_ge_one` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L316-L324

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.general_ideal_md_ge_one (a cA b bPriv eIn : Int)
    (hpriv : b - bPriv <= eIn)
    (hmd : a - bPriv + cA >= 1) :
    a + cA - b + eIn >= 1 := by sorry
