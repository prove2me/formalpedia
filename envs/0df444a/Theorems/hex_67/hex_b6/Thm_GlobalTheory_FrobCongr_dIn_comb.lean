-- Prove2me | Theorems.hex_67.hex_b6.Thm_GlobalTheory_FrobCongr_dIn_comb
-- name    : GlobalTheory.FrobCongr.dIn_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:14.362424+00:00
-- url     : https://prove2.me/theorems/67b6a80c-c4b7-5351-acff-218744829f9a
-- title:
--   Frob Congr: d In comb
-- statement:
--   The Frob Congr construction uses the d In comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryFrobeniusCommuteModPQuasiLog.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryFrobeniusCommuteModPQuasiLog.lean#L59-L67

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_15.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryFrobeniusCommuteModPQuasiLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobCongr

theorem GlobalTheory.FrobCongr.dIn_comb {B Q σ ι : Type} [CommRing B] [CommRing Q] [Algebra B Q] [Fintype ι]
    (b : ι → B) (e : ι → MvPowerSeries σ Q) (he : ∀ i, DIn (⊤ : Ideal B) (e i)) :
    DIn (⊤ : Ideal B) (comb b e) := by sorry
