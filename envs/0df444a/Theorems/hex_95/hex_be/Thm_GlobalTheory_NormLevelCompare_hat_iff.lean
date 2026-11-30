-- Prove2me | Theorems.hex_95.hex_be.Thm_GlobalTheory_NormLevelCompare_hat_iff
-- name    : GlobalTheory.NormLevelCompare.hat_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:09.367341+00:00
-- url     : https://prove2.me/theorems/95bee713-a598-5484-911c-07c6dd3eb633
-- title:
--   Norm Level Compare: hat iff
-- statement:
--   The Norm Level Compare construction uses the hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L216-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L216-L249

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
include he

theorem GlobalTheory.NormLevelCompare.hat_iff {V : Type} [AddCommGroup V] [Module ℚ V] (L : Set V)
    (x : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic V) : tr e V x ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L ↔ x ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.hat L := by sorry
