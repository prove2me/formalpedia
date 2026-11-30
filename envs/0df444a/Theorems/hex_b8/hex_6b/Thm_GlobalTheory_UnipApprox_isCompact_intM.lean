-- Prove2me | Theorems.hex_b8.hex_6b.Thm_GlobalTheory_UnipApprox_isCompact_intM
-- name    : GlobalTheory.UnipApprox.isCompact_intM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:01:33.043483+00:00
-- url     : https://prove2.me/theorems/b86b8bc0-e1a4-4e37-95b5-d239f8a8ae38
-- title:
--   Unip Approx: is Compact int M
-- statement:
--   The Unip Approx construction uses the is Compact int M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L658-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L658-L663

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
variable [TopologicalSpace (Bf I)] [IsTopologicalRing (Bf I)]
omit [IsTopologicalRing (Bf I)]

theorem GlobalTheory.UnipApprox.isCompact_intM (hc : IsCompact (IntAf I.F I.E : Set (Bf I))) : IsCompact (intM I) := by sorry
