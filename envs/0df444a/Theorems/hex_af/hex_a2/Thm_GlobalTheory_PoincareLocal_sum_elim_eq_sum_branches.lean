-- Prove2me | Theorems.hex_af.hex_a2.Thm_GlobalTheory_PoincareLocal_sum_elim_eq_sum_branches
-- name    : GlobalTheory.PoincareLocal.sum_elim_eq_sum_branches
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:05.858045+00:00
-- url     : https://prove2.me/theorems/afa26bfc-ab55-4647-9aa7-9caa5374e8ab
-- title:
--   Poincare Local: sum elim eq sum branches
-- statement:
--   The Poincare Local construction uses the sum elim eq sum branches property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialComparableTsum.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialComparableTsum.lean#L11-L34

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_43.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialComparableTsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareLocal
open scoped Classical

theorem GlobalTheory.PoincareLocal.sum_elim_eq_sum_branches {e m : ℕ} (σ : Fin m → Option (Fin e))
    (inj : ∀ i i' k, σ i = some k → σ i' = some k → i = i') (t : Fin e → ℝ) :
    (∑ i, Option.elim (σ i) 0 t) = ∑ k, if ∃ i, σ i = some k then t k else 0 := by sorry
