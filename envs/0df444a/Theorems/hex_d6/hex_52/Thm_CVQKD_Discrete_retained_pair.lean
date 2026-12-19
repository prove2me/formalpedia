-- Prove2me | Theorems.hex_d6.hex_52.Thm_CVQKD_Discrete_retained_pair
-- name    : CVQKD.Discrete.retained_pair
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:05.886484+00:00
-- url     : https://prove2.me/theorems/d65241b3-90b3-542a-8578-ed609a4eee9d
-- title:
--   retained pair (Discrete.Protocol.Split)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Split` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.retained_pair`) establishes the formalized property **retained pair** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Split a coherent amplitude before dephasing or summing the flags.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 11 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.retained_pair` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.retained_pair (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r) (L : Levels m →L[ℂ] Levels m) (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive) (ht : ∀ X, TraceClass.trace (Φ X) = TraceClass.trace X) (U : J → ModeUnitary n) (x y : Joint n H) (hxy : Integrable (retainedDensity A L Φ U (x+y))) (hx : Integrable (retainedDensi...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Split.lean#L29-L71

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Split a coherent amplitude before dephasing or summing the flags. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ}
open CVQKD.TraceClass CVQKD.Invariant
variable {m l k : ℕ} {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem CVQKD.Discrete.retained_pair (A : ScoreTest n m l) (B : ScoreTest n m k)
    (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    (L : Levels m →L[ℂ] Levels m) (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, TraceClass.trace (Φ X) = TraceClass.trace X)
    (U : J → ModeUnitary n) (x y : Joint n H)
    (hxy : Integrable (retainedDensity A L Φ U (x+y)))
    (hx : Integrable (retainedDensity A L Φ U x)) (hy : Integrable (retainedDensity B L Φ U y))
    {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx' : retainedMass A L Φ U x ≤ a*X) (hy' : retainedMass B L Φ U y ≤ b*Y) :
    retainedMass A L Φ U (x+y) ≤ (a+b)*(X+Y) := by sorry
