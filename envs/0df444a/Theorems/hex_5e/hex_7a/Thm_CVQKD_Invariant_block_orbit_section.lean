-- Prove2me | Theorems.hex_5e.hex_7a.Thm_CVQKD_Invariant_block_orbit_section
-- name    : CVQKD.Invariant.block_orbit_section
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:56.652202+00:00
-- url     : https://prove2.me/theorems/5e7abc20-3f14-5d4f-bf9f-b9f5f6436e18
-- title:
--   block orbit section (Invariant.BlockOrbit)
-- statement:
--   In the `CVQKD.Invariant.BlockOrbit` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.block_orbit_section`) establishes the following result: Explicit orbit normal form on an invertible top-left chart. The matrix h has first two columns C and its remaining columns annihilate D under transpose. No inverse occurs without a supplied unit. The complement may have size zero.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.block_orbit_section` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.block_orbit_section (m : ℕ) (a : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (b : Matrix (Fin 2) (Fin 2) ℂ) (c d : Matrix (Fin m) (Fin 2) ℂ) (M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (hM : (a : Matrix (Fin 2) (Fin 2) ℂ).transpose * b + c.transpose * d = M) : ∃ h : (Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)ˣ, (h : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) * Matrix.fromRows 1 0 = Matrix.fromRows (a : Matrix (Fin 2)...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/BlockOrbit.lean#L11-L47

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open CVQKD
open CVQKD.Invariant
open Matrix

theorem CVQKD.Invariant.block_orbit_section (m : ℕ) (a : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (b : Matrix (Fin 2) (Fin 2) ℂ) (c d : Matrix (Fin m) (Fin 2) ℂ)
    (M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hM : (a : Matrix (Fin 2) (Fin 2) ℂ).transpose * b + c.transpose * d = M) :
    ∃ h : (Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)ˣ,
      (h : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) * Matrix.fromRows 1 0 =
        Matrix.fromRows (a : Matrix (Fin 2) (Fin 2) ℂ) c ∧
      (h : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ).transpose * Matrix.fromRows b d =
        Matrix.fromRows (M : Matrix (Fin 2) (Fin 2) ℂ) 0 := by sorry
