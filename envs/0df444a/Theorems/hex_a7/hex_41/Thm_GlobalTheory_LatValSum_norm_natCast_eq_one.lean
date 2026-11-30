-- Prove2me | Theorems.hex_a7.hex_41.Thm_GlobalTheory_LatValSum_norm_natCast_eq_one
-- name    : GlobalTheory.LatValSum.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:23.156356+00:00
-- url     : https://prove2.me/theorems/a7411a8a-9f1b-5f87-8eca-1a050db65ec7
-- title:
--   Lat Val Sum: norm nat Cast eq one
-- statement:
--   The Lat Val Sum construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelve.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelve.lean#L17-L22

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
noncomputable section
open GlobalTheory GlobalTheory.LatValSum

theorem GlobalTheory.LatValSum.norm_natCast_eq_one {q : ℕ} [Fact q.Prime] {n : ℕ} (hn : n.Coprime q) : ‖(n : ℂ_[q])‖ = 1 := by sorry
