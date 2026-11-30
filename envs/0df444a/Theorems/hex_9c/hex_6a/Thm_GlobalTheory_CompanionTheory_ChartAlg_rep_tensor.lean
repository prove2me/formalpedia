-- Prove2me | Theorems.hex_9c.hex_6a.Thm_GlobalTheory_CompanionTheory_ChartAlg_rep_tensor
-- name    : GlobalTheory.CompanionTheory.ChartAlg.rep_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:51.106201+00:00
-- url     : https://prove2.me/theorems/9c6ae306-e9cf-5c8f-b134-760901f0c575
-- title:
--   Chart Alg: rep tensor
-- statement:
--   The Chart Alg construction uses the rep tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L371-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L371-L436

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {I : Ideal R} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {V : X.Opens} [Algebra O Γ(X, V)]

theorem GlobalTheory.CompanionTheory.ChartAlg.rep_tensor (hstr : algebraMap O Γ(X, V) = strV q V)
    (hκ : ∀ a, κ a = Ideal.Quotient.mk I (algebraMap O R a)) (hV : IsAffineOpen V)
    (y : PtOver X q κ ((R ⊗[O] Γ(X, V)) ⧸
      I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V))))
    (h1 : ∀ r, y.1.1 (Ideal.Quotient.mk I r) = Ideal.Quotient.mk _ (r ⊗ₜ[O] (1 : Γ(X, V))))
    (g : Γ(X, V) →+* (R ⊗[O] Γ(X, V)) ⧸
      I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)))
    (hg : ∀ f, g f = Ideal.Quotient.mk _ ((1 : R) ⊗ₜ[O] f))
    (h2 : y.1.2 = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec)
    (B' : CommRingCat.{0}) (y' : PtOver X q κ B') (hy' : ⊤ ≤ y'.1.2 ⁻¹ᵁ V) :
    ∃! φ : (R ⊗[O] Γ(X, V)) ⧸ I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] Γ(X, V)) →+* B',
      (ptFun X q κ).map (CommRingCat.ofHom φ) y = y' := by sorry
