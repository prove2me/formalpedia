-- Prove2me | Theorems.hex_9f.hex_82.Thm_UpperTheory_Esk_OrbitCoverLemmas_orbit_tsum_smul
-- name    : UpperTheory.Esk.OrbitCoverLemmas.orbit_tsum_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:34.595636+00:00
-- url     : https://prove2.me/theorems/9f82cc7e-7dc8-5ad2-a90d-6c6ed153af9e
-- title:
--   Orbit Cover Lemmas: orbit tsum smul
-- statement:
--   The Orbit Cover Lemmas construction uses the orbit tsum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/OrbitCoverProof.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/OrbitCoverProof.lean#L16-L19

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreBis
import Definitions.hex_75.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_OrbitCoverProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitCoverLemmas
variable {G Y : Type} [Group G] [Countable G] [MeasurableSpace Y] [MulAction G Y]
omit [Countable G] [MeasurableSpace Y]

theorem UpperTheory.Esk.OrbitCoverLemmas.orbit_tsum_smul (u : Y → ℝ) (g : G) (y : Y) :
    ∑' h : G, u (h • g • y) = ∑' h : G, u (h • y) := by sorry
