-- Prove2me | Theorems.hex_92.hex_a2.Thm_ModelDimension_Near_IsChart_crd_bor
-- name    : ModelDimension.Near.IsChart.crd_bor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:03:52.050441+00:00
-- url     : https://prove2.me/theorems/92a2c742-7a95-51cd-88cd-bc2a1030b474
-- title:
--   Is Chart: crd bor
-- statement:
--   The Is Chart construction uses the crd bor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsTanIff.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/IsTanIff.lean#L78-L88

import Mathlib
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_7a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsTanIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
  {R R' : Type} [CommRing R] [CommRing R']
variable {U : Y.X.Opens} (hU : IsAffineOpen U) {n : ℕ} (v₀ : Fin n → (Sp (DualNumber Γ(Y.X, U)) ⟶ Y.t.G.left))
variable {Y hU v₀}

theorem ModelDimension.Near.IsChart.crd_bor (hC : IsChart Y hU v₀) [Algebra c.F R] {t : Ix Dw → Rˣ} {y y' : FrPt Xo c R}
    (h : FrBor t y y') (τ : E →+* ℂ) :
    ∃ C : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R, C.BlockTriangular id ∧ (∀ i, C i i = t (some ⟨τ, i⟩)) ∧
      ∀ (f : Γ(Y.X, U) →+* R), Small.ptY Y y = spMap f ≫ hU.fromSpec →
        ∀ (g u : Matrix (Fin n) (Fin (Dw.mult τ)) R), (∀ i, Crd Y hU v₀ f (fun j => g j i) (Small.tanY Y y τ i)) →
          (∀ i, Crd Y hU v₀ f (fun j => u j i) (Small.tanY Y y' τ i)) → g * C = u := by sorry
