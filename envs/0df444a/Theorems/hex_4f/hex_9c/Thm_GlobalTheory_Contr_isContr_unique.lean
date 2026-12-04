-- Prove2me | Theorems.hex_4f.hex_9c.Thm_GlobalTheory_Contr_isContr_unique
-- name    : GlobalTheory.Contr.isContr_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:16:08.740032+00:00
-- url     : https://prove2.me/theorems/4f9c45c5-c50e-5bf6-817e-f0800cd313a0
-- title:
--   Contr: is Contr unique
-- statement:
--   The Contr construction uses the is Contr unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TprodNeZeroOfNe.lean#L48-L51

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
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
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
variable {H₁ H₂ FF : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup FF] [InnerProductSpace ℂ FF] [CompleteSpace FF]
omit [CompleteSpace H₁] [CompleteSpace FF]

theorem GlobalTheory.Contr.isContr_unique {Tm : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] FF} {It It' : FF →ₗ[ℂ] H₂ →ₛₗ[starRingEnd ℂ] H₁}
    (h : IsContr Tm It) (h' : IsContr Tm It') : It = It' := by sorry
