-- Prove2me | Theorems.hex_49.hex_b2.Thm_GlobalTheory_DiagVol_RowIdx_row_inv_iff
-- name    : GlobalTheory.DiagVol.RowIdx.row_inv_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:31:13.288827+00:00
-- url     : https://prove2.me/theorems/49b221d8-bedd-419d-a146-207ed14da086
-- title:
--   Row Idx: row inv iff
-- statement:
--   The Row Idx construction uses the row inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjIntegralGLRowCongruence.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjIntegralGLRowCongruence.lean#L39-L46

import Mathlib
import Definitions.hex_65.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdL
import Definitions.hex_ec.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIntegralGLRowCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.DiagVol ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.DiagVol GlobalTheory.DiagVol.RowIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DiagVol.RowIdx.row_inv_iff {R : Type} [CommRing R] (M N : GL ι R) (t : ι) :
    (M⁻¹ * N).val t = (1 : Matrix ι ι R) t ↔ (M⁻¹).val t = (N⁻¹).val t := by sorry
