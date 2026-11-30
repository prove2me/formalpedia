-- Prove2me | Theorems.hex_70.hex_3f.Thm_GlobalTheory_QuatTop_continuous_coord_imK
-- name    : GlobalTheory.QuatTop.continuous_coord_imK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:20.782044+00:00
-- url     : https://prove2.me/theorems/703f1a8b-b5ef-4c28-9328-caea1c9ec9c3
-- title:
--   Quat Top: continuous coord im K
-- statement:
--   The Quat Top construction uses the continuous coord im K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionAlgebraTopologicalRing.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionAlgebraTopologicalRing.lean#L21-L22

import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionAlgebraTopologicalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QuatTop
variable {R : Type} [CommRing R] [TopologicalSpace R] {a b : R}

theorem GlobalTheory.QuatTop.continuous_coord_imK : Continuous (fun x : ℍ[R, a, b] => x.imK) := by sorry
