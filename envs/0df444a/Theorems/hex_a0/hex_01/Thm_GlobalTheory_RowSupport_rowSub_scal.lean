-- Prove2me | Theorems.hex_a0.hex_01.Thm_GlobalTheory_RowSupport_rowSub_scal
-- name    : GlobalTheory.RowSupport.rowSub_scal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:45.383584+00:00
-- url     : https://prove2.me/theorems/a0014aec-f00e-510d-bdcb-20a662618a92
-- title:
--   Row Support: row Sub scal
-- statement:
--   The Row Support construction uses the row Sub scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDegreeBoundOfRowUnitaryInvariantPairing.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDegreeBoundOfRowUnitaryInvariantPairing.lean#L35-L53

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDegreeBoundOfRowUnitaryInvariantPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.RowSupport
open Classical

theorem GlobalTheory.RowSupport.rowSub_scal {ι : Type} [Fintype ι] {m n : ℕ} (τ : ι) (α : ι × Fin m × Fin n →₀ ℕ) :
    rowSub n τ (scal m) (MvPolynomial.monomial α 1) =
      Complex.exp Complex.I ^ (∑ v, if v.1 = τ then α v else 0) • MvPolynomial.monomial α 1 := by sorry
