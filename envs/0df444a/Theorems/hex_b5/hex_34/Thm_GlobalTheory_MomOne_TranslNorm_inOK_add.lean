-- Prove2me | Theorems.hex_b5.hex_34.Thm_GlobalTheory_MomOne_TranslNorm_inOK_add
-- name    : GlobalTheory.MomOne.TranslNorm.inOK_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:35:06.258905+00:00
-- url     : https://prove2.me/theorems/b534c03d-8ac9-52c0-8e3b-ef10b6f35ee0
-- title:
--   Transl Norm: in OK add
-- statement:
--   The Transl Norm construction uses the in OK add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormTranslatePowerCombLeCoprimeTranslation.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormTranslatePowerCombLeCoprimeTranslation.lean#L32-L35

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateCoprimeOrderNotIncreaseThetaCombNormStatement
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormTranslatePowerCombLeCoprimeTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TranslNorm

theorem GlobalTheory.MomOne.TranslNorm.inOK_add {d : ℕ} {x y : ℂ} (hx : InOK d x) (hy : InOK d y) : InOK d (x + y) := by sorry
