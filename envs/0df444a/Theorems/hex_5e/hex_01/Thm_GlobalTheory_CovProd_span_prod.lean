-- Prove2me | Theorems.hex_5e.hex_01.Thm_GlobalTheory_CovProd_span_prod
-- name    : GlobalTheory.CovProd.span_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:36:20.625134+00:00
-- url     : https://prove2.me/theorems/5e016440-7898-5cc9-8bab-40dd9b09d231
-- title:
--   Cov Prod: span prod
-- statement:
--   The Cov Prod construction uses the span prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteLatticeCovolumeSplitLatticeProd.lean#L84-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteLatticeCovolumeSplitLatticeProd.lean#L84-L117

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory.LatFacts Module
noncomputable section
open GlobalTheory GlobalTheory.CovProd
variable (E : Type) [Field E] [NumberField E] (k : ℕ)

theorem GlobalTheory.CovProd.span_prod {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N] {ι κ : Type}
    (b : Basis ι ℝ M) (c : Basis κ ℝ N) :
    Submodule.span ℤ (Set.range (b.prod c)) =
      (Submodule.span ℤ (Set.range b)).prod (Submodule.span ℤ (Set.range c)) := by sorry
