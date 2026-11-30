-- Prove2me | Theorems.hex_74.hex_a1.Thm_GlobalTheory_HCXi_LeOne_gv_mul
-- name    : GlobalTheory.HCXi.LeOne.gv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:13:12.675803+00:00
-- url     : https://prove2.me/theorems/74a1486e-b550-4281-9694-36c6c742f391
-- title:
--   Le One: gv mul
-- statement:
--   The Le One construction uses the gv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/SphericalFunctionLeOne.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/SphericalFunctionLeOne.lean#L15-L22

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.LeOne

theorem GlobalTheory.HCXi.LeOne.gv_mul {k r : ℕ} {a b : Mat k r} (ha : a ∈ GV k r) (hb : b ∈ GV k r) : a * b ∈ GV k r := by sorry
