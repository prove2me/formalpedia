-- Prove2me | Theorems.hex_98.hex_f6.Thm_GlobalTheory_UnipApprox_map_adj
-- name    : GlobalTheory.UnipApprox.map_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:48:25.639624+00:00
-- url     : https://prove2.me/theorems/98f68d5f-95e4-5ff5-ad5f-72a17c5aa4ba
-- title:
--   Unip Approx: map adj
-- statement:
--   The Unip Approx construction uses the map adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L231-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L231-L237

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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnipApprox.map_adj {B : Type} [CommRing B] {s : A →+* A} {s' : B →+* B} (ι : A →+* B)
    (h : ∀ a, ι (s a) = s' (ι a)) (J K x : Matrix n n A) :
    (adj s J K x).map ι = adj s' (J.map ι) (K.map ι) (x.map ι) := by sorry
