-- Prove2me | Theorems.hex_69.hex_52.Thm_GlobalTheory_HalfGeo_IntProof_intO_eq
-- name    : GlobalTheory.HalfGeo.IntProof.intO_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:19:11.846943+00:00
-- url     : https://prove2.me/theorems/6952fbe6-f8ed-5a4c-8cd3-dc253193ff8c
-- title:
--   Int Proof: int O eq
-- statement:
--   The Int Proof construction uses the int O eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityResult.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityResult.lean#L15-L16

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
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
open GlobalTheory.HalfGeo
open Formalism.MainNotions.DIV.Cons (intO)
open scoped NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.IntProof

theorem GlobalTheory.HalfGeo.IntProof.intO_eq (p : ℕ) [Fact p.Prime] : intO ℂ_[p] = (𝓞_ℂ_[p]).toSubring := by sorry
