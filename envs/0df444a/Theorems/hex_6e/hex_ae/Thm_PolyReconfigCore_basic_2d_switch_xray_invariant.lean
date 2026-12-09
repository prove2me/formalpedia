-- Prove2me | Theorems.hex_6e.hex_ae.Thm_PolyReconfigCore_basic_2d_switch_xray_invariant
-- name    : PolyReconfigCore.basic_2d_switch_xray_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:18:57.583819+00:00
-- url     : https://prove2.me/theorems/6eae876e-7833-500f-88e2-f940af7abe7e
-- title:
--   Basic 2d switch xray invariant: Theorem 2 (Universal 2D Basic-Switch Row/Column X-Ray Invariance):
-- statement:
--   Theorem 2 (Universal 2D Basic-Switch Row/Column X-Ray Invariance):
--       For ALL entries a, b, c, d and ANY switch amplitude s : Int, adding the basic switch
--       [[+s, -s], [-s, +s]] preserves both row sums and both column sums identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolyReconfigCore.basic_2d_switch_xray_invariant` from `lean/PolyReconfigCore.lean` (`ARR-2026-2FNF76TQBF8W0SRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean#L81-L89

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem PolyReconfigCore.basic_2d_switch_xray_invariant (a b c d s : Int) :
    ((a + s) + (b - s) = a + b) ∧
    ((c - s) + (d + s) = c + d) ∧
    ((a + s) + (c - s) = a + c) ∧
    ((b - s) + (d + s) = b + d) := by sorry
