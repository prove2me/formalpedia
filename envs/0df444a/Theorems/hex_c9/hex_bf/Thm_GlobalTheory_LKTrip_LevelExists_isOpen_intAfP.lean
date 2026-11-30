-- Prove2me | Theorems.hex_c9.hex_bf.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_intAfP
-- name    : GlobalTheory.LKTrip.LevelExists.isOpen_intAfP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:09:47.900906+00:00
-- url     : https://prove2.me/theorems/c9bf82dc-d6d0-4b6b-9e60-704bee2f4797
-- title:
--   Level Exists: is Open int Af P
-- statement:
--   The Level Exists construction uses the is Open int Af P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L38-L42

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

theorem GlobalTheory.LKTrip.LevelExists.isOpen_intAfP (p : ℕ) : IsOpen (intAfP p : Set (AfP p)) := by sorry
