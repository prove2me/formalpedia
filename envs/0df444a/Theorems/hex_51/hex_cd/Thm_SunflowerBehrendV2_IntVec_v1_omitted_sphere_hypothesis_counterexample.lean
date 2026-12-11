-- Prove2me | Theorems.hex_51.hex_cd.Thm_SunflowerBehrendV2_IntVec_v1_omitted_sphere_hypothesis_counterexample
-- name    : SunflowerBehrendV2.IntVec.v1_omitted_sphere_hypothesis_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:48:48.423203+00:00
-- url     : https://prove2.me/theorems/51cdfe57-7064-5f94-bce4-299d43fce210
-- title:
--   V1 omitted sphere hypothesis counterexample: Theorem 1.4 (Formal 2D Counterexample Proving Necessity of ||u||^2 = R — Resolving v1 Objection):
-- statement:
--   Theorem 1.4 (Formal 2D Counterexample Proving Necessity of ||u||^2 = R — Resolving v1 Objection):
--       In Z^2, u = (1, 1) with g1 = (2, 0) and g2 = (0, 2) satisfies ||g1||^2 = ||g2||^2 = 4 and
--       g1 + g2 = 2 * u, YET g1 != u because ||u||^2 = 2 != 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SunflowerBehrendV2.IntVec.v1_omitted_sphere_hypothesis_counterexample` from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L297-L309

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.IntVec.v1_omitted_sphere_hypothesis_counterexample :
    let u  : IntVec 2 := cons 1 (cons 1 nil)
    let g1 : IntVec 2 := cons 2 (cons 0 nil)
    let g2 : IntVec 2 := cons 0 (cons 2 nil)
    sqNorm g1 = 4 ∧ sqNorm g2 = 4 ∧ sqNorm u = 2 ∧
    vsum 2 [g1, g2] = vscale 2 u ∧ g1 ≠ u := by sorry
