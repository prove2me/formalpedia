-- Prove2me | Theorems.hex_d7.hex_b8.Thm_PositivityTheory_KB_CentralizerFixed_span_units
-- name    : PositivityTheory.KB.CentralizerFixed.span_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:46.272084+00:00
-- url     : https://prove2.me/theorems/d7b89f31-db16-40b4-80cb-f1540d331e80
-- title:
--   Centralizer Fixed: span units
-- statement:
--   The Centralizer Fixed construction uses the span units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/LamSApply.lean#L65-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/LamSApply.lean#L65-L109

import Mathlib
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable (L : Type) [Field L] [NumberField L]

theorem PositivityTheory.KB.CentralizerFixed.span_units : ∃ l : List (𝓞 L)ˣ, ∀ t : InfinitePlace L → ℝ,
    t ∈ Submodule.span ℝ (insert (fun _ => (1 : ℝ))
      {x | ∃ u ∈ l, (fun w : InfinitePlace L => Real.log (w ((u : 𝓞 L) : L))) = x}) := by sorry
