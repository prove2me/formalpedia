-- Prove2me | Theorems.hex_d6.hex_65.Thm_CVQKD_Discrete_Instrument_word_bound
-- name    : CVQKD.Discrete.Instrument.word_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:07.8747+00:00
-- url     : https://prove2.me/theorems/d665986b-1f57-5d8d-9cae-77f83b11e702
-- title:
--   word bound (Discrete.Gaussian.Recovered)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Recovered` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Instrument.word_bound`) establishes the following result: Selection can depend on the honest word. Every branch may have a different input field. The same instrument is used throughout.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Instrument.word_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Instrument.word_bound (D : Instrument H J E) (w : J → Words n m → H) (p : Words n m → Prop) (ρ : HermitianTC H) (a : ℝ) (h : ∀ j, (∑ r, rankOne ℂ (w j r) (w j r)) ≤ a • operator ρ) : operator (∑ r, if p r then ∑ j, diagonalBlock j (D.apply (rankOneHermitian (w j r))) else 0) ≤ a • operator (D.reference ρ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Recovered.lean#L29-L56

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant
variable {n m l : ℕ} {J H E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Discrete.Instrument.word_bound (D : Instrument H J E)
    (w : J → Words n m → H) (p : Words n m → Prop) (ρ : HermitianTC H) (a : ℝ)
    (h : ∀ j, (∑ r, rankOne ℂ (w j r) (w j r)) ≤ a • operator ρ) :
    operator (∑ r, if p r then
      ∑ j, diagonalBlock j (D.apply (rankOneHermitian (w j r))) else 0) ≤
        a • operator (D.reference ρ) := by sorry
