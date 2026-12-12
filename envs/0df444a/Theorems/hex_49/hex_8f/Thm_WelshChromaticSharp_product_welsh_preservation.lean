-- Prove2me | Theorems.hex_49.hex_8f.Thm_WelshChromaticSharp_product_welsh_preservation
-- name    : WelshChromaticSharp.product_welsh_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:04:54.782213+00:00
-- url     : https://prove2.me/theorems/498f492b-d73c-52b7-b8a2-8e30c5364e86
-- title:
--   Product welsh preservation: Product Preservation Identity & Sign-Split Lemma (algebraic engine of Theorem 1.2(i)-(ii)):
-- statement:
--   Product Preservation Identity & Sign-Split Lemma (algebraic engine of Theorem 1.2(i)-(ii)):
--       (a) Δ_{fg} = f0^2 Δ_g + gm * gp * Δ_f identically in Z;
--       (b) if gm * gp ≥ 0, Δ_f ≥ 0, Δ_g ≥ 0, then Δ_{fg} ≥ 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WelshChromaticSharp.product_welsh_preservation` from `lean/WelshChromaticSharp.lean` (`ARR-2026-28RSMA452B9F4V5T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and E", AIRR.SCIENCE record ARR-2026-28RSMA452B9F4V5T, https://airr.science/papers/ARR-2026-28RSMA452B9F4V5T/ (DOI: 10.5281/zenodo.24731708) — lean/WelshChromaticSharp.lean#L3390-L3412

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem WelshChromaticSharp.product_welsh_preservation (fm f0 fp gm g0 gp : Int) :
    ((f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp) =
      (f0 * f0) * (g0 * g0 - gm * gp) + (gm * gp) * (f0 * f0 - fm * fp)) ∧
    (0 ≤ gm * gp → 0 ≤ f0 * f0 - fm * fp → 0 ≤ g0 * g0 - gm * gp →
      0 ≤ (f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp)) := by sorry
