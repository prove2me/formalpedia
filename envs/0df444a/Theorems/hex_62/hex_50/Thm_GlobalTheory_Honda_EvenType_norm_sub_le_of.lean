-- Prove2me | Theorems.hex_62.hex_50.Thm_GlobalTheory_Honda_EvenType_norm_sub_le_of
-- name    : GlobalTheory.Honda.EvenType.norm_sub_le_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:24:21.763837+00:00
-- url     : https://prove2.me/theorems/62503028-2b4f-53a7-b8a8-141068448961
-- title:
--   Even Type: norm sub le of
-- statement:
--   The Even Type construction uses the norm sub le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L74-L76

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_44.hex_7f.Thm_Formalism_FG_KeyVAux_norm_sub_le_of
import Theorems.hex_f8.hex_52.Thm_Formalism_LT_InverseIntegralClassesKeyFacts_norm_sub_le_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type}

theorem GlobalTheory.Honda.EvenType.norm_sub_le_of {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by sorry
