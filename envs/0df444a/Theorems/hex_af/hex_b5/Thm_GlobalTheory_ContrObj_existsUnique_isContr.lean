-- Prove2me | Theorems.hex_af.hex_b5.Thm_GlobalTheory_ContrObj_existsUnique_isContr
-- name    : GlobalTheory.ContrObj.existsUnique_isContr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:57.072503+00:00
-- url     : https://prove2.me/theorems/afb5d63f-8c63-56ae-81b0-0890a1e4677b
-- title:
--   Contr Obj: exists Unique is Contr
-- statement:
--   The Contr Obj construction uses the exists Unique is Contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUniqueIsContr.lean#L39-L53

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_81.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIsContr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.ContrObj
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
variable {H₁ H₂ FF : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup FF] [InnerProductSpace ℂ FF]

theorem GlobalTheory.ContrObj.existsUnique_isContr [CompleteSpace H₁] {Tm : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] FF} (hI : IsIsoBilin Tm) :
    ∃! It : FF →ₗ[ℂ] H₂ →ₛₗ[starRingEnd ℂ] H₁, IsContr Tm It := by sorry
