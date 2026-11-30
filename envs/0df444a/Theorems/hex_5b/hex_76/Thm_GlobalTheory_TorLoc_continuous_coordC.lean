-- Prove2me | Theorems.hex_5b.hex_76.Thm_GlobalTheory_TorLoc_continuous_coordC
-- name    : GlobalTheory.TorLoc.continuous_coordC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:33.552143+00:00
-- url     : https://prove2.me/theorems/5b76acc3-66de-5da7-af41-2470c0b50074
-- title:
--   Tor Loc: continuous coord C
-- statement:
--   The Tor Loc construction uses the continuous coord C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialZeroLocusCoordinates.lean#L446-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialZeroLocusCoordinates.lean#L446-L447

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorLoc
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)

theorem GlobalTheory.TorLoc.continuous_coordC {R : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R] :
    Continuous (coordC D R) := by sorry
