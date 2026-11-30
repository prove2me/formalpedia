-- Prove2me | Theorems.hex_a6.hex_9f.Thm_GlobalTheory_WigSh_ContrPlus_herm_sum_smul_left
-- name    : GlobalTheory.WigSh.ContrPlus.herm_sum_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:23:09.151679+00:00
-- url     : https://prove2.me/theorems/a69fc6a5-4eb9-595b-9da3-a222376b72d9
-- title:
--   Contr Plus: herm sum smul left
-- statement:
--   The Contr Plus construction uses the herm sum smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpNormSumSmulSqLe.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpNormSumSmulSqLe.lean#L13-L18

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpNormSumSmulSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory GlobalTheory.WigSh GlobalTheory.WigSh.ContrPlus

theorem GlobalTheory.WigSh.ContrPlus.herm_sum_smul_left {ι κ : Type} [Fintype ι] [Fintype κ] (H : Matrix ι ι ℂ) (l : κ → ℂ) (B : κ → ι → ℂ)
    (w : ι → ℂ) : herm H (∑ c, l c • B c) w = ∑ c, l c * herm H (B c) w := by sorry
