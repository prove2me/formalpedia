-- Prove2me | Theorems.hex_a3.hex_98.Thm_GlobalTheory_SgInf_continuous_eucl
-- name    : GlobalTheory.SgInf.continuous_eucl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:37.792128+00:00
-- url     : https://prove2.me/theorems/a3982de3-fc9b-52e0-b273-4ab27297dfc1
-- title:
--   Sg Inf: continuous eucl
-- statement:
--   The Sg Inf construction uses the continuous eucl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L298-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L298-L301

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf
open IsomBound FrameBound

theorem GlobalTheory.SgInf.continuous_eucl {N : ℕ} : Continuous (eucl : (Fin N → ℂ) → ℝ) := by sorry
