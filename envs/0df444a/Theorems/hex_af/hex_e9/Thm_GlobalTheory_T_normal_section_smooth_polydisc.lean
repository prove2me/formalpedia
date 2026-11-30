-- Prove2me | Theorems.hex_af.hex_e9.Thm_GlobalTheory_T_normal_section_smooth_polydisc
-- name    : GlobalTheory.T.normal_section_smooth_polydisc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:51.159342+00:00
-- url     : https://prove2.me/theorems/afe9d968-35a2-49f9-8d23-6d2c7c703b7d
-- title:
--   T: normal section smooth polydisc
-- statement:
--   The T construction uses the normal section smooth polydisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalSectionSmoothPolydiscStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalSectionSmoothPolydiscStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normal_section_smooth_polydisc : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∀ i, ∃ f : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin e → ℂ) 1) ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) 1, normSec (L i) (s i) (ψ.symm z) ^ 2 = Option.elim (σ i) 1 (fun k => ‖z k‖ ^ 2) * Real.exp (-f z) := by sorry
