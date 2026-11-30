-- Prove2me | Theorems.hex_a0.hex_dc.Thm_GlobalTheory_finSigmaFinEquiv_val_eq_range
-- name    : GlobalTheory.finSigmaFinEquiv_val_eq_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:49:16.66016+00:00
-- url     : https://prove2.me/theorems/a0dc61ef-f922-5a1f-964b-f59d79b9cb8b
-- title:
--   Global Theory: fin Sigma Fin Equiv val eq range
-- statement:
--   The Global Theory construction uses the fin Sigma Fin Equiv val eq range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L9-L18

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.finSigmaFinEquiv_val_eq_range {s : ℕ} (t : Fin s → ℕ) (x : (a : Fin s) × Fin (t a)) :
    ((finSigmaFinEquiv x : Fin (∑ a, t a)) : ℕ) =
      (∑ i ∈ Finset.range x.1, (fun i : ℕ => if h : i < s then t ⟨i, h⟩ else 0) i) + x.2 := by sorry
