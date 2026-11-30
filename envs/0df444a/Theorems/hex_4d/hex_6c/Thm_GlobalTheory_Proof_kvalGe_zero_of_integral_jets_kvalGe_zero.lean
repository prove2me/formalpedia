-- Prove2me | Theorems.hex_4d.hex_6c.Thm_GlobalTheory_Proof_kvalGe_zero_of_integral_jets_kvalGe_zero
-- name    : GlobalTheory.Proof.kvalGe_zero_of_integral_jets.kvalGe_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:55.321759+00:00
-- url     : https://prove2.me/theorems/4d6c1ed7-8436-5600-a353-9f5f5736e660
-- title:
--   kval Ge zero of integral jets: kval Ge zero
-- statement:
--   The kval Ge zero of integral jets construction uses the kval Ge zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeZeroOfIntegralJets.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeZeroOfIntegralJets.lean#L8-L23

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeZeroOfIntegralJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Classical
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.kvalGe_zero_of_integral_jets

theorem GlobalTheory.Proof.kvalGe_zero_of_integral_jets.kvalGe_zero : ∀ (Lt : Type) [Fintype Lt] [DecidableEq Lt] (N0 N1 l : ℕ) [Fact l.Prime]
    (nu : Lt → YoungDiagram) (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]),
    Formalism.DworkPowerSeriesWeights.JetsIntegral Th → product_zeroth_first_parts.KvalGe N0 N1 l nu Th 0 := by sorry
