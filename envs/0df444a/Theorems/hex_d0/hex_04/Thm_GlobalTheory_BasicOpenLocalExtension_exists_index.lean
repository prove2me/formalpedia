-- Prove2me | Theorems.hex_d0.hex_04.Thm_GlobalTheory_BasicOpenLocalExtension_exists_index
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_index
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:04.156775+00:00
-- url     : https://prove2.me/theorems/d00407a5-2eeb-5054-85c2-20e0ec66d938
-- title:
--   Basic Open Local Extension: exists index
-- statement:
--   The Basic Open Local Extension construction uses the exists index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L90-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L90-L124

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension

theorem GlobalTheory.BasicOpenLocalExtension.exists_index {S T X Y : Scheme.{0}} (f : X ⟶ S) [UniversallyClosed f] (q : Y ⟶ S)
    (j : T ⟶ Y) [IsDominant j] (g : T ⟶ X) (hq : g ≫ f = j ≫ q) {ι : Type} (U : ι → X.Opens)
    (hU : IsOpenCover U) (hg : ∀ i (W : T.Opens), W ≤ g ⁻¹ᵁ U i) (y : Y) :
    ∃ i, ∀ (V : Y.Opens) (s : Γ(Y, V)) (a : Γ(X, U i)), y ∈ V →
      j.app V s * g.appLE (U i) (j ⁻¹ᵁ V) (hg _ _) a = 1 → y ∈ Y.basicOpen s := by sorry
