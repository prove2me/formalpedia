-- Prove2me | Theorems.hex_4a.hex_19.Thm_GlobalTheory_AmpleSpan_embedsBy_of_isPullback
-- name    : GlobalTheory.AmpleSpan.embedsBy_of_isPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:19:15.143939+00:00
-- url     : https://prove2.me/theorems/4a19f6c7-ba4c-4904-9c4e-ade65875d714
-- title:
--   Ample Span: embeds By of is Pullback
-- statement:
--   The Ample Span construction uses the embeds By of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L609-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L609-L621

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

theorem GlobalTheory.AmpleSpan.embedsBy_of_isPullback [UniversallyClosed A.hom] (hL : L.IsLB) (hA : VeryAmpleAt A L N)
    {U : S.Opens} (hU : IsAffineOpen U) [IsAffine Y'] {φ : X' ⟶ A.left} {f' : X' ⟶ Y'}
    {g : Y' ⟶ U.toScheme} (sq : IsPullback φ f' A.hom (g ≫ U.ι)) {K : Type} [Fintype K]
    {ε : K → ℤ} (hε : ∑ k, ε k = N) {ι : Type} [Fintype ι]
    (t : ι → LB.Sec (LB.LinComb L (fun _ : K => φ) ε)) (ht : ∀ s, InSpan f' t s) :
    EmbedsBy f' t ∧ ∀ t₀ : LB.Sec (LB.LinComb L (fun _ : K => φ) ε),
      IsAffineOpen (nonzeroLocus t₀) ∧ ∀ r : ι → Γ(X', nonzeroLocus t₀),
        (∀ l, IsRatio (t l) t₀ (r l)) → Function.Surjective
          (MvPolynomial.eval₂Hom (f'.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) := by sorry
