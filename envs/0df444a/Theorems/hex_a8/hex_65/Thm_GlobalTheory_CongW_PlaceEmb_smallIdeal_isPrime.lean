-- Prove2me | Theorems.hex_a8.hex_65.Thm_GlobalTheory_CongW_PlaceEmb_smallIdeal_isPrime
-- name    : GlobalTheory.CongW.PlaceEmb.smallIdeal_isPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:31.135507+00:00
-- url     : https://prove2.me/theorems/a86577cd-f4e3-5f27-b3b7-9d1b0f5b2e1f
-- title:
--   Place Emb: small Ideal is Prime
-- statement:
--   The Place Emb construction uses the small Ideal is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L42-L53

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CongW.PlaceEmb.smallIdeal_isPrime (σ : K →+* PadicAlgCl p) : (smallIdeal σ).IsPrime := by sorry
