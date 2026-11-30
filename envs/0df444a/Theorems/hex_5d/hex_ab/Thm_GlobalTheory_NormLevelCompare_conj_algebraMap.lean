-- Prove2me | Theorems.hex_5d.hex_ab.Thm_GlobalTheory_NormLevelCompare_conj_algebraMap
-- name    : GlobalTheory.NormLevelCompare.conj_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:11.756789+00:00
-- url     : https://prove2.me/theorems/5dab62d7-8271-5387-affc-409bce9fc81d
-- title:
--   Norm Level Compare: conj algebra Map
-- statement:
--   The Norm Level Compare construction uses the conj algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L516-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L516-L527

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]

theorem GlobalTheory.NormLevelCompare.conj_algebraMap (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {c : K ≃ₐ[ℚ] K} (hc : c δ = -δ)
    (x : K) : IsCMField.complexConj E (algebraMap K E x) = algebraMap K E (c x) := by sorry
