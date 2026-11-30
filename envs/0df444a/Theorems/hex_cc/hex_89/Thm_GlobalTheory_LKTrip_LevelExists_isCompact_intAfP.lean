-- Prove2me | Theorems.hex_cc.hex_89.Thm_GlobalTheory_LKTrip_LevelExists_isCompact_intAfP
-- name    : GlobalTheory.LKTrip.LevelExists.isCompact_intAfP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:09:45.877057+00:00
-- url     : https://prove2.me/theorems/cc8969a0-41d1-4758-92d3-7a205c2d5ce4
-- title:
--   Level Exists: is Compact int Af P
-- statement:
--   The Level Exists construction uses the is Compact int Af P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L44-L62

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists

theorem GlobalTheory.LKTrip.LevelExists.isCompact_intAfP (p : ℕ) : IsCompact (intAfP p : Set (AfP p)) := by sorry
