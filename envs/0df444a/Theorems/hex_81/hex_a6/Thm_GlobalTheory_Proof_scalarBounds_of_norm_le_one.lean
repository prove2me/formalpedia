-- Prove2me | Theorems.hex_81.hex_a6.Thm_GlobalTheory_Proof_scalarBounds_of_norm_le_one
-- name    : GlobalTheory.Proof.scalarBounds_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:15.14517+00:00
-- url     : https://prove2.me/theorems/81a69556-a53b-4e64-9131-61a17898e90e
-- title:
--   Proof: scalar Bounds of norm le one
-- statement:
--   The Proof construction uses the scalar Bounds of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOne.lean#L27-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOne.lean#L27-L79

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_53.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOne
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
open GlobalTheory.Proof.ScalarPart

theorem GlobalTheory.Proof.scalarBounds_of_norm_le_one :
    ∀ {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ)
      (D : Fin m → Set X), (∀ i y, normSec (L i) (s i) y ≤ 1) →
      (∀ y, y ∉ ⋃ i, D i → ∀ i, normSec (L i) (s i) y ≠ 0) → ScalarBounds L s D := by sorry
