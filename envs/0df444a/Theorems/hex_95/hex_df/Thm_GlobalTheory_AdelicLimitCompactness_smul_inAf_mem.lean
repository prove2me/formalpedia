-- Prove2me | Theorems.hex_95.hex_df.Thm_GlobalTheory_AdelicLimitCompactness_smul_inAf_mem
-- name    : GlobalTheory.AdelicLimitCompactness.smul_inAf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:15.707955+00:00
-- url     : https://prove2.me/theorems/95df5599-96a6-5ce9-9f7b-05602ac13c89
-- title:
--   Adelic Limit Compactness: smul in Af mem
-- statement:
--   The Adelic Limit Compactness construction uses the smul in Af mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L84-L85

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}
variable [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.AdelicLimitCompactness.smul_inAf_mem {a : AfP p} (ha : IsIntAf a) (x : D.La) : a • inAf D x ∈ LaHat D := by sorry
