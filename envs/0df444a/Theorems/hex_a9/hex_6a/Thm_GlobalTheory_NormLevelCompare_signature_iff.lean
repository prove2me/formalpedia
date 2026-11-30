-- Prove2me | Theorems.hex_a9.hex_6a.Thm_GlobalTheory_NormLevelCompare_signature_iff
-- name    : GlobalTheory.NormLevelCompare.signature_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:14.744922+00:00
-- url     : https://prove2.me/theorems/a96a5538-e3af-55d2-948a-cb3b7980b1d4
-- title:
--   Norm Level Compare: signature iff
-- statement:
--   The Norm Level Compare construction uses the signature iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L563-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L563-L564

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
omit [Algebra K E] [IsCMField E] [IsScalarTower ℚ E W] [Module (𝓞 E) W]
  [IsScalarTower (𝓞 E) E W]

theorem GlobalTheory.NormLevelCompare.signature_iff (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (p q : ℕ) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasSignature E h p q ↔ ∀ τ, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasSignatureAt h τ p q := by sorry
