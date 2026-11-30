-- Prove2me | Theorems.hex_aa.hex_c0.Thm_GlobalTheory_T_section_norm_local_formula
-- name    : GlobalTheory.T.section_norm_local_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:14.48289+00:00
-- url     : https://prove2.me/theorems/aac08210-dd61-4feb-bed4-dbfa6f99e1fa
-- title:
--   T: section norm local formula
-- statement:
--   The T construction uses the section norm local formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionNormLocalFormulaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionNormLocalFormulaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormula
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.section_norm_local_formula : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → AnalyticAt ℂ (s i (ψ.symm z) ∘ ψ.symm) z ∧ s i (ψ.symm z) (ψ.symm z) ≠ 0 ∧ (fun y => normSec (L i) (s i) (ψ.symm y) ^ 2) =ᶠ[nhds z] (fun y => ‖(s i (ψ.symm z) ∘ ψ.symm) y‖ ^ 2 * Real.exp (-2 * ((L i).φ (ψ.symm z) ∘ ψ.symm) y)) := by sorry
