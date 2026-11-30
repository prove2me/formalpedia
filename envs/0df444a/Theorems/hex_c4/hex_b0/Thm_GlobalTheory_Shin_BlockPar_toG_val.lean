-- Prove2me | Theorems.hex_c4.hex_b0.Thm_GlobalTheory_Shin_BlockPar_toG_val
-- name    : GlobalTheory.Shin.BlockPar.toG_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:38.347142+00:00
-- url     : https://prove2.me/theorems/c4b0c07c-898e-4f8b-b08e-dfe05d477e20
-- title:
--   Block Par: to G val
-- statement:
--   The Block Par construction uses the to G val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L76-L77

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlockPar
variable {F : Type} [Field F] {a b : ℕ}

theorem GlobalTheory.Shin.BlockPar.toG_val {m : ℕ} {M : Matrix (Fin m) (Fin m) F} (h : IsUnit M) : ((toG M : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = M := by sorry
