-- Prove2me | Theorems.hex_71.hex_01.Thm_GlobalTheory_HoweBridge_main
-- name    : GlobalTheory.HoweBridge.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:59.325962+00:00
-- url     : https://prove2.me/theorems/7101314b-2247-5084-858b-2803d19669a4
-- title:
--   Howe Bridge: main
-- statement:
--   The Howe Bridge construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityOfMinguez.lean#L162-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityOfMinguez.lean#L162-L186

import Mathlib
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverseStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZeroStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_HoweZero_main
import Theorems.hex_37.hex_4b.Thm_GlobalTheory_OmTwist_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweBridge

theorem GlobalTheory.HoweBridge.main : GlobalTheory.Published.MinguezThetaGL → GlobalTheory.Published.HoweDualityGL := by sorry
