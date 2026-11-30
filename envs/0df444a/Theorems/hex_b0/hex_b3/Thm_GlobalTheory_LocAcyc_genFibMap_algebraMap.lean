-- Prove2me | Theorems.hex_b0.hex_b3.Thm_GlobalTheory_LocAcyc_genFibMap_algebraMap
-- name    : GlobalTheory.LocAcyc.genFibMap_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:44:48.633132+00:00
-- url     : https://prove2.me/theorems/b0b35a46-c3cc-5007-b6a3-8940641f235a
-- title:
--   Loc Acyc: gen Fib Map algebra Map
-- statement:
--   The Loc Acyc construction uses the gen Fib Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenFibMapAlgebraMap.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenFibMapAlgebraMap.lean#L17-L20

import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.genFibMap_algebraMap {T E O : Type} [CommRing T] [CommRing E] [CommRing O] [Algebra T E]
    [Algebra T O] (ψ : E →ₐ[T] O) (e : E) :
    genFibMap ψ (algebraMap E (GenFib T E) e) = algebraMap O (GenFib T O) (ψ e) := by sorry
