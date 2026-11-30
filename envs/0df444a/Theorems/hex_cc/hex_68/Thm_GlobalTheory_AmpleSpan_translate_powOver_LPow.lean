-- Prove2me | Theorems.hex_cc.hex_68.Thm_GlobalTheory_AmpleSpan_translate_powOver_LPow
-- name    : GlobalTheory.AmpleSpan.translate_powOver_LPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:20:46.013452+00:00
-- url     : https://prove2.me/theorems/cc68beb3-0eb0-41ec-9385-5b746ef4f95b
-- title:
--   Ample Span: translate pow Over LPow
-- statement:
--   The Ample Span construction uses the translate pow Over LPow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L662-L674
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L662-L674

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}

theorem GlobalTheory.AmpleSpan.translate_powOver_LPow (hL : L.IsLB) (N : ℕ) {U : S.Opens} (T : Over S)
    (g : T.left ⟶ U.toScheme) (hg : g ≫ U.ι = T.hom) :
    ∃ h : (T ⊗ A).left ⟶ (A.hom ⁻¹ᵁ U).toScheme, h ≫ (A.hom ⁻¹ᵁ U).ι = (snd T A).left ∧
      IsPullback h (fst T A).left (A.hom ∣_ U) g ∧
      (∀ s : LB.Sec (powOver A L U N), ∃! s' : LB.Sec (LPow A L N T),
        GeneratorPullback.SecScal L _ _ s' _ _ s h 1) ∧
      (IsIso g → ∃ E : LB.Sec (powOver A L U N) ≃ LB.Sec (LPow A L N T),
        ∀ s s', GeneratorPullback.SecScal L _ _ s' _ _ s h 1 ↔ E s = s') := by sorry
