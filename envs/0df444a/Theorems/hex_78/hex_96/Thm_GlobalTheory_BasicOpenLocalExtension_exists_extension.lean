-- Prove2me | Theorems.hex_78.hex_96.Thm_GlobalTheory_BasicOpenLocalExtension_exists_extension
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_extension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:33:02.958165+00:00
-- url     : https://prove2.me/theorems/789671f5-d377-5e30-8ea0-253b03d0a7d4
-- title:
--   Basic Open Local Extension: exists extension
-- statement:
--   The Basic Open Local Extension construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L128-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L128-L164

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

theorem GlobalTheory.BasicOpenLocalExtension.exists_extension {S T X Y : Scheme.{0}} [IsReduced T] [X.IsSeparated] (f : X ⟶ S)
    [UniversallyClosed f] (q : Y ⟶ S) (j : T ⟶ Y) [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    (g : T ⟶ X) (hq : g ≫ f = j ≫ q) {ι : Type} [DecidableEq ι] (U : ι → X.Opens)
    (hU : IsOpenCover U) (hUa : ∀ i, IsAffineOpen (U i)) (hg : ∀ i (W : T.Opens), W ≤ g ⁻¹ᵁ U i)
    {κ : ι → Type} (a : ∀ i, κ i → Γ(X, U i)) (o : ∀ i, κ i) (ho : ∀ i, a i (o i) = 1)
    (hgen : ∀ i, Subring.closure
      (Set.range (f.appLE ⊤ (U i) (le_preimage_top f _)) ∪ Set.range (a i)) = ⊤)
    (D : (∀ i, κ i) → Y.Opens) (hD : IsOpenCover D) (s : ∀ J' J, Γ(Y, D J))
    (hs : ∀ J' J, Y.basicOpen (s J' J) ≤ D J')
    (hrel : ∀ J i x, j.app (D J) (s (Function.update J i x) J) *
      g.appLE (U i) (j ⁻¹ᵁ D J) (hg _ _) (a i (J i)) = g.appLE (U i) (j ⁻¹ᵁ D J) (hg _ _) (a i x)) :
    ∃ π : Y ⟶ X, j ≫ π = g := by sorry
