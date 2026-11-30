-- Prove2me | Theorems.hex_6f.hex_85.Thm_GlobalTheory_CellLowerScalar_det_relEmb_scalar
-- name    : GlobalTheory.CellLowerScalar.det_relEmb_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:42:13.287993+00:00
-- url     : https://prove2.me/theorems/6f8527d2-84eb-576a-8476-89c92456f49f
-- title:
--   Cell Lower Scalar: det rel Emb scalar
-- statement:
--   The Cell Lower Scalar construction uses the det rel Emb scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L68-L73

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CellLowerScalar.det_relEmb_scalar {M : Bool → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (n : Bool → Bool → ℕ) (h01 : n false true = 0) (h11 : n true true = 1)
    (f : ∀ i, (Σ j, Fin (n i j)) ≃ M i) (ϖ : kˣ) (i : Bool) :
    GeneralLinearGroup.det
        (relEmb k f (fun i j => GeneralLinearGroup.scalar (Fin (n i j)) (cond j ϖ 1)) i) = cond i ϖ 1 := by sorry
