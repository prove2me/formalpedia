-- Prove2me | Theorems.hex_64.hex_3a.Thm_GlobalTheory_CellLowerScalar_relDeltaHalf_rows_scalar
-- name    : GlobalTheory.CellLowerScalar.relDeltaHalf_rows_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:42:20.945778+00:00
-- url     : https://prove2.me/theorems/643a2d35-eff1-53b3-a5fa-ab4d01f4e88b
-- title:
--   Cell Lower Scalar: rel Delta Half rows scalar
-- statement:
--   The Cell Lower Scalar construction uses the rel Delta Half rows scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L57-L66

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

theorem GlobalTheory.CellLowerScalar.relDeltaHalf_rows_scalar (n : Bool → Bool → ℕ) (h01 : n false true = 0) (h11 : n true true = 1)
    (ϖ : kˣ) :
    relDeltaHalf k (fun i j => Fin (n i j))
      (fun i j => GeneralLinearGroup.scalar (Fin (n i j)) (cond j ϖ 1)) =
        absPow k (-((n true false : ℕ) : ℂ) / 2) ϖ := by sorry
