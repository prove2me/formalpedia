-- Prove2me | Theorems.hex_7c.hex_8e.Thm_GlobalTheory_ThK_SoPolSplit_exists_interp
-- name    : GlobalTheory.ThK.SoPolSplit.exists_interp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:17:24.556622+00:00
-- url     : https://prove2.me/theorems/7c8ea0c4-73c7-55a5-8c42-66d8cf2051a8
-- title:
--   So Pol Split: exists interp
-- statement:
--   The So Pol Split construction uses the exists interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L10-L49

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit

theorem GlobalTheory.ThK.SoPolSplit.exists_interp {α : Type} (K : Submodule ℂ (α → ℂ)) [FiniteDimensional ℂ K] :
    ∃ (r : ℕ) (p : Fin r → α) (e : Fin r → α → ℂ), (∀ s, e s ∈ K) ∧ ∀ f ∈ K, f = ∑ s, f (p s) • e s := by sorry
