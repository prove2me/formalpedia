-- Prove2me | Theorems.hex_5c.hex_b7.Thm_GlobalTheory_CellLowerScalar_detTensor_apply
-- name    : GlobalTheory.CellLowerScalar.detTensor_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:42:18.972557+00:00
-- url     : https://prove2.me/theorems/5cb7a8aa-9b8b-55dc-a1f2-1efedc7e9aa2
-- title:
--   Cell Lower Scalar: det Tensor apply
-- statement:
--   The Cell Lower Scalar construction uses the det Tensor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L29-L40

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellLowerScalar
open GlobalTheory.SplitWeil

theorem GlobalTheory.CellLowerScalar.detTensor_apply {k : Type} [Field k] {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (χ₁ χ₂ : kˣ →* ℂˣ) (l : Levi k (Two a b)) (x : TensorProduct ℂ ℂ ℂ) :
    ((extTensor (detRep a χ₁) (detRep b χ₂)).comp (leviTwo k a b).symm.toMonoidHom) l x =
      ((χ₁ (GeneralLinearGroup.det (l false)) * χ₂ (GeneralLinearGroup.det (l true)) : ℂˣ) : ℂ) • x := by sorry
