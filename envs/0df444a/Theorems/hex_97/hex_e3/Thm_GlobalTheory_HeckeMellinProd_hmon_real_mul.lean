-- Prove2me | Theorems.hex_97.hex_e3.Thm_GlobalTheory_HeckeMellinProd_hmon_real_mul
-- name    : GlobalTheory.HeckeMellinProd.hmon_real_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T14:04:05.941836+00:00
-- url     : https://prove2.me/theorems/97e3e29f-dd35-40ea-8a4a-f2ff6b004684
-- title:
--   Hecke Mellin Prod: hmon real mul
-- statement:
--   The Hecke Mellin Prod construction uses the hmon real mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralHeckeMellinGaussIntegrandEqProdGamma.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralHeckeMellinGaussIntegrandEqProdGamma.lean#L12-L17

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormWt
import Definitions.hex_48.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussZero
import Definitions.hex_21.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTerm
import Definitions.hex_9e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GammaIntegralExpSubstitutionRealLineStatement
import Definitions.hex_14.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralHeckeMellinGaussIntegrandEqProdGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HeckeMellinProd

theorem GlobalTheory.HeckeMellinProd.hmon_real_mul (n : ℤ) (c : ℝ) (z : ℂ) :
    GlobalTheory.HeckeTheta.hmon n ((c : ℂ) * z) = (c : ℂ) ^ n.natAbs * GlobalTheory.HeckeTheta.hmon n z := by sorry
