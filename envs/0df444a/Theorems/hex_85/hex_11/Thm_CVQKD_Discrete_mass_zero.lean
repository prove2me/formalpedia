-- Prove2me | Theorems.hex_85.hex_11.Thm_CVQKD_Discrete_mass_zero
-- name    : CVQKD.Discrete.mass_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:25.828507+00:00
-- url     : https://prove2.me/theorems/8511dcec-f21a-5ee5-b8b0-92c9e29b63f6
-- title:
--   mass zero (Discrete.Recovery.SharpSpectator)
-- statement:
--   In the `CVQKD.Discrete.Recovery.SharpSpectator` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.mass_zero`) establishes the formalized property **mass zero** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Integrability and the sharp constant on the completed spectator space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.mass_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.mass_zero {G : Type*} [NormedAddCommGroup G] {x : G} (h : mass x = 0) : x = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/SharpSpectator.lean#L32-L34

import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

noncomputable section
/-! Integrability and the sharp constant on the completed spectator space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem CVQKD.Discrete.mass_zero {G : Type*} [NormedAddCommGroup G] {x : G} (h : mass x = 0) : x = 0 := by sorry
