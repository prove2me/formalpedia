-- Prove2me | Theorems.hex_52.hex_29.Thm_GlobalTheory_Proof_boundary_norm_zero_iff_open_compl_main
-- name    : GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:55:43.621474+00:00
-- url     : https://prove2.me/theorems/5229751c-1221-5939-8552-8bcf6292682d
-- title:
--   boundary norm zero iff open compl: main
-- statement:
--   The boundary norm zero iff open compl construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryNormZeroIffOpenCompl.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryNormZeroIffOpenCompl.lean#L21-L54

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenCompl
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.boundary_norm_zero_iff_open_compl

theorem GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) :
    IsBoundary A L s D → (∀ i y, normSec (L i) (s i) y = 0 ↔ y ∈ D i) ∧ IsOpen (⋃ i, D i)ᶜ := by sorry
