-- Prove2me | Theorems.hex_a2.hex_12.Thm_GlobalTheory_HalfGeo_IntProof_intSt
-- name    : GlobalTheory.HalfGeo.IntProof.intSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:56:09.031788+00:00
-- url     : https://prove2.me/theorems/a21222a2-17bd-552d-bb42-d482e095de56
-- title:
--   Int Proof: int St
-- statement:
--   The Int Proof construction uses the int St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityResult.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityResult.lean#L18-L23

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

theorem GlobalTheory.HalfGeo.IntProof.intSt : IntSt := by sorry
