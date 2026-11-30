-- Prove2me | Theorems.hex_8a.hex_3d.Thm_GlobalTheory_NormLevelCompare_ideleClauses_iff
-- name    : GlobalTheory.NormLevelCompare.ideleClauses_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:34:52.952146+00:00
-- url     : https://prove2.me/theorems/8a3d9ae6-0514-54f0-bacd-05c01f685d7a
-- title:
--   Norm Level Compare: idele Clauses iff
-- statement:
--   The Norm Level Compare construction uses the idele Clauses iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L301-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L301-L323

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
variable {K : Type} [Field K] [NumberField K]
include he

theorem GlobalTheory.NormLevelCompare.ideleClauses_iff :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.IdeleNormScaleAt K ↔ ∀ s : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Idele K,
      (∃! q : ℚ, 0 < q ∧ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond s q) ∧
      ∀ q : ℚ, 0 < q → IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond s q →
        (∃ x : Kˣ, Algebra.norm ℚ (x : K) = q⁻¹) ∧ (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsUnitIdele s → q = 1) := by sorry
