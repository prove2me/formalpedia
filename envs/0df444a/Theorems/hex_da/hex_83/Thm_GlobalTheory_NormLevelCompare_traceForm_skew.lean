-- Prove2me | Theorems.hex_da.hex_83.Thm_GlobalTheory_NormLevelCompare_traceForm_skew
-- name    : GlobalTheory.NormLevelCompare.traceForm_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:26.329262+00:00
-- url     : https://prove2.me/theorems/da834af9-bfc3-5b29-974c-e3e0d79ab95b
-- title:
--   Norm Level Compare: trace Form skew
-- statement:
--   The Norm Level Compare construction uses the trace Form skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L568-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L568-L574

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
variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
  [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
omit [Algebra K E] [IsScalarTower ℚ E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem GlobalTheory.NormLevelCompare.traceForm_skew {h : W →ₗ[ℚ] W →ₗ[ℚ] E} (hh : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsHermitian h) {ξ : E}
    (hξ : IsCMField.complexConj E ξ = -ξ) (x y : W) :
    IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ y x = -IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ x y := by sorry
