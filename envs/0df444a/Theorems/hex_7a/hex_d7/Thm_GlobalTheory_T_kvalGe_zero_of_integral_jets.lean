-- Prove2me | Theorems.hex_7a.hex_d7.Thm_GlobalTheory_T_kvalGe_zero_of_integral_jets
-- name    : GlobalTheory.T.kvalGe_zero_of_integral_jets
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:13:51.252143+00:00
-- url     : https://prove2.me/theorems/7ad7b49a-8829-55bf-b258-b17bc0d8de90
-- title:
--   T: kval Ge zero of integral jets
-- statement:
--   The T construction uses the kval Ge zero of integral jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeZeroOfIntegralJetsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeZeroOfIntegralJetsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeZeroOfIntegralJets
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeZeroOfIntegralJetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kvalGe_zero_of_integral_jets : ∀ (Lt : Type) [Fintype Lt] [DecidableEq Lt] (N0 N1 l : ℕ) [Fact l.Prime] (nu : Lt → YoungDiagram) (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]), Formalism.DworkPowerSeriesWeights.JetsIntegral Th → product_zeroth_first_parts.KvalGe N0 N1 l nu Th 0 := by sorry
