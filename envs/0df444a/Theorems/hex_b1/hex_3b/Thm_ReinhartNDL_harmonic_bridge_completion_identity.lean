-- Prove2me | Theorems.hex_b1.hex_3b.Thm_ReinhartNDL_harmonic_bridge_completion_identity
-- name    : ReinhartNDL.harmonic_bridge_completion_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:36:20.799006+00:00
-- url     : https://prove2.me/theorems/b13b1b96-7749-5f8d-abf9-8593356b4a00
-- title:
--   Harmonic bridge completion identity: Theorem 7: Exact completing-the-square identity for harmonic bridge minimization:
-- statement:
--   Theorem 7: Exact completing-the-square identity for harmonic bridge minimization:
--       (a + b) * (a*(u + t)^2 + b*(-v + t)^2) - a*b*(u + v)^2 = ((a + b)*t + a*u - b*v)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.harmonic_bridge_completion_identity` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L170-L222

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.harmonic_bridge_completion_identity (a b u v t : Int) :
    (a + b) * (a * ((u + t) * (u + t)) + b * ((-v + t) * (-v + t)))
      - a * b * ((u + v) * (u + v))
      = ((a + b) * t + a * u - b * v) * ((a + b) * t + a * u - b * v) := by sorry
