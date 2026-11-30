-- Prove2me | Theorems.hex_d5.hex_da.Thm_GlobalTheory_HenQ_Regroup_mem_fin
-- name    : GlobalTheory.HenQ.Regroup.mem_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:50.361816+00:00
-- url     : https://prove2.me/theorems/d5da0757-7b49-575f-a4d1-159c9f80c832
-- title:
--   Regroup: mem fin
-- statement:
--   The Regroup construction uses the mem fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L25-L35

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField

theorem GlobalTheory.HenQ.Regroup.mem_fin (E : Type) [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    v.asIdeal ∈
      IsDedekindDomain.primesOverFinset
        (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal
        (NumberField.RingOfIntegers E) := by sorry
