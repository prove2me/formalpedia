-- Prove2me | Theorems.hex_7f.hex_6d.Thm_GlobalTheory_boundary_chart_facts
-- name    : GlobalTheory.boundary_chart_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:46.849312+00:00
-- url     : https://prove2.me/theorems/7f6d8754-ed00-5491-8c36-3e9c2fdae48a
-- title:
--   Global Theory: boundary chart facts
-- statement:
--   The Global Theory construction uses the boundary chart facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionNormLocalFormula.lean#L8-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionNormLocalFormula.lean#L8-L66

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormula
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
open GlobalTheory

theorem GlobalTheory.boundary_chart_facts {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (hB : IsBoundary A L s D) (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ))
    (hψ : IsCompatChart A ψ) (z : Fin e → ℂ) (hz : z ∈ ψ.target) (hD : ψ.symm z ∉ D i) :
    AnalyticAt ℂ (s i (ψ.symm z) ∘ ψ.symm) z ∧ s i (ψ.symm z) (ψ.symm z) ≠ 0 ∧
      (fun y => normSec (L i) (s i) (ψ.symm y) ^ 2) =ᶠ[nhds z]
        (fun y => ‖(s i (ψ.symm z) ∘ ψ.symm) y‖ ^ 2 *
          Real.exp (-2 * ((L i).φ (ψ.symm z) ∘ ψ.symm) y)) := by sorry
