-- Prove2me | Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
-- name    : GlobalTheory.HostSplit.split_of_one_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:47:05.008768+00:00
-- url     : https://prove2.me/theorems/b77df643-2007-50f3-b93c-1791bdbf5234
-- title:
--   Host Split: split of one mod
-- statement:
--   The Host Split construction uses the split of one mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NcardPrimesOverOfStabilizer.lean#L73-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NcardPrimesOverOfStabilizer.lean#L73-L110

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.HostSplit

theorem GlobalTheory.HostSplit.split_of_one_mod : ∀ (R : Ranks) (H : Host R) (p : ℕ), p.Prime → p % (H.QS * H.q * H.d) = 1 →
    (placesOver H.E p).ncard = Module.finrank ℚ H.E ∧ H.cls p = PrimeClass.splitK := by sorry
