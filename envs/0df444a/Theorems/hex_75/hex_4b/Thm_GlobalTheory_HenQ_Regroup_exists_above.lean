-- Prove2me | Theorems.hex_75.hex_4b.Thm_GlobalTheory_HenQ_Regroup_exists_above
-- name    : GlobalTheory.HenQ.Regroup.exists_above
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:13.775848+00:00
-- url     : https://prove2.me/theorems/754b23ce-04a9-500b-bccf-5794e474e05a
-- title:
--   Regroup: exists above
-- statement:
--   The Regroup construction uses the exists above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L61-L73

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

theorem GlobalTheory.HenQ.Regroup.exists_above (E : Type) [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 ℚ)) : ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 ℚ) = v := by sorry
