-- Prove2me | Theorems.hex_b2.hex_6e.Thm_CVQKD_Discrete_scalar_score_mass
-- name    : CVQKD.Discrete.scalar_score_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:06.72259+00:00
-- url     : https://prove2.me/theorems/b26e230f-afa6-5884-a8f3-226db6b7e267
-- title:
--   scalar score mass (Discrete.Recovery.Spectator)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Spectator` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.scalar_score_mass`) establishes the formalized property **scalar score mass** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Spectator extension of the optical row inequality. Finite partial sums over an arbitrary Hilbert basis avoid a separability assumption on the spectator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 7 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.scalar_score_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.scalar_score_mass {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c) (v : Mode) : ∑ i, scoreWeight s h a (q i) y * mass (inner ℂ (sampleKet L i) v) ≤ ENNReal.ofReal c * ∫⁻ x : ℂ, (piWeight * scoreWeight s h a x y) * mass (inner ℂ (oneModeCoherent x) v)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Spectator.lean#L46-L61

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution

noncomputable section
/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem CVQKD.Discrete.scalar_score_mass {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖(phasedMap s h a y q L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c) (v : Mode) :
    ∑ i, scoreWeight s h a (q i) y * mass (inner ℂ (sampleKet L i) v) ≤
      ENNReal.ofReal c * ∫⁻ x : ℂ, (piWeight * scoreWeight s h a x y) *
        mass (inner ℂ (oneModeCoherent x) v) := by sorry
