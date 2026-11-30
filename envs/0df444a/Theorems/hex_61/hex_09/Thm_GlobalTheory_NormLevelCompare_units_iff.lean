-- Prove2me | Theorems.hex_61.hex_09.Thm_GlobalTheory_NormLevelCompare_units_iff
-- name    : GlobalTheory.NormLevelCompare.units_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:08.526771+00:00
-- url     : https://prove2.me/theorems/6109949b-7a0d-5de2-b288-1ed3702f78c6
-- title:
--   Norm Level Compare: units iff
-- statement:
--   The Norm Level Compare construction uses the units iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L256-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L256-L260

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

theorem GlobalTheory.NormLevelCompare.units_iff (ν : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Afˣ) :
    ue e ν ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHatUnits ↔ ν ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.ZhatUnits := by sorry
