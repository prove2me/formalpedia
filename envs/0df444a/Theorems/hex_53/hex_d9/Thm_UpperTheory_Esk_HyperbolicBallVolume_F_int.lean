-- Prove2me | Theorems.hex_53.hex_d9.Thm_UpperTheory_Esk_HyperbolicBallVolume_F_int
-- name    : UpperTheory.Esk.HyperbolicBallVolume.F_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:04:34.893265+00:00
-- url     : https://prove2.me/theorems/53d9918a-6ecd-43cb-90be-bc1822f14542
-- title:
--   Hyperbolic Ball Volume: F int
-- statement:
--   The Hyperbolic Ball Volume construction uses the F int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicBallVolumeProof.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicBallVolumeProof.lean#L14-L47

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_23.hex_32.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicBallVolumeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicBallVolume
open UpperTheory.Esk

theorem UpperTheory.Esk.HyperbolicBallVolume.F_int : IntegrableOn F (Ioi 0) := by sorry
