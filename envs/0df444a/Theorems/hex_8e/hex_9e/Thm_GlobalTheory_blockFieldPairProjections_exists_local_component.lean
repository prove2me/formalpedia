-- Prove2me | Theorems.hex_8e.hex_9e.Thm_GlobalTheory_blockFieldPairProjections_exists_local_component
-- name    : GlobalTheory.blockFieldPairProjections.exists_local_component
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:07.822118+00:00
-- url     : https://prove2.me/theorems/8e9e7a80-fdbe-57ca-b9b8-71353125734c
-- title:
--   block Field Pair Projections: exists local component
-- statement:
--   The block Field Pair Projections construction uses the exists local component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L389-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L389-L463

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
open Formalism.AUTREP Formalism.L2.NG

theorem GlobalTheory.blockFieldPairProjections.exists_local_component {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} (π : FinTyp L n) (s : SplitPlace L)
    (W : Submodule ℂ (GAf L n → ℂ)) (hW : W ≤ π.S) (h0 : W ≠ ⊥)
    (hst : ∀ x : GAf L n, TrivOutside {s.v} x → ∀ f ∈ W, rt L n x f ∈ W)
    (hirr : ∀ W' ≤ W, (∀ x : GAf L n, TrivOutside {s.v} x → ∀ f ∈ W', rt L n x f ∈ W') → W' = ⊥ ∨ W' = W) :
    ∃ τ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)), GlobalTheory.HeightCounting.IsLocS π.S s τ := by sorry
