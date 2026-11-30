-- Prove2me | Theorems.hex_c7.hex_4f.Thm_GlobalTheory_NormLevelCompare_multiplier_iff
-- name    : GlobalTheory.NormLevelCompare.multiplier_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:59.703757+00:00
-- url     : https://prove2.me/theorems/c74fb84b-34da-44ec-b691-5902d9da71a5
-- title:
--   Norm Level Compare: multiplier iff
-- statement:
--   The Norm Level Compare construction uses the multiplier iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L342-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L342-L349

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
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
omit [Module E W] [IsScalarTower ℚ E W]

theorem GlobalTheory.NormLevelCompare.multiplier_iff (ψ : LinearMap.BilinForm ℚ W)
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) (ν : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Afˣ) :
    IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier ψ (cj e W g) (ue e ν) ↔ IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasMultiplier ψ g ν := by sorry
