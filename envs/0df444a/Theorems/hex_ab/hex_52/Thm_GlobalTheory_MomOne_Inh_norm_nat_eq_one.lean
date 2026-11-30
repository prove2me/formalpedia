-- Prove2me | Theorems.hex_ab.hex_52.Thm_GlobalTheory_MomOne_Inh_norm_nat_eq_one
-- name    : GlobalTheory.MomOne.Inh.norm_nat_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:19.10982+00:00
-- url     : https://prove2.me/theorems/ab52ecf9-6184-5559-95a1-9ec0f3f856ad
-- title:
--   Inh: norm nat eq one
-- statement:
--   The Inh construction uses the norm nat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L44-L47

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
import Theorems.hex_6c.hex_d4.Thm_GlobalTheory_MomOne_Basic_norm_nat_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Cardinal
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Inh

theorem GlobalTheory.MomOne.Inh.norm_nat_eq_one {q : ℕ} [Fact q.Prime] (n : ℕ) (h : ¬ q ∣ n) : ‖(n : ℂ_[q])‖ = 1 := by sorry
