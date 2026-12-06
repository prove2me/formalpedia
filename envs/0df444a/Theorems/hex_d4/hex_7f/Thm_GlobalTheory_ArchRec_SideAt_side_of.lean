-- Prove2me | Theorems.hex_d4.hex_7f.Thm_GlobalTheory_ArchRec_SideAt_side_of
-- name    : GlobalTheory.ArchRec.SideAt.side_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:11.823665+00:00
-- url     : https://prove2.me/theorems/d47fbddb-1b7e-5005-901a-773295c4c136
-- title:
--   Side At: side of
-- statement:
--   The Side At construction uses the side of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsRealPlaceActAsFockPolynomials.lean#L110-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsRealPlaceActAsFockPolynomials.lean#L110-L206

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SideAt

theorem GlobalTheory.ArchRec.SideAt.side_of {ι σ Z G : Type} [Monoid G] {n p q : ℕ} (ρ : G →* Module.End ℂ (Z → ℂ)) (at' : Mn n → G)
    (pt : MvPolynomial ι ℂ →ₗ[ℂ] (Z → ℂ)) (hpt : Function.Injective pt)
    (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ) (φ : Mat p q → Mn n) (c : ℚ)
    (a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ))
    (hexp : ∀ (x : Ix p q → ℝ) (t : ℝ),
      φ (Matrix.diagonal fun j => Complex.exp (((t * x j : ℝ) : ℂ) * Complex.I)) = NormedSpace.exp (t • φ (dI x)))
    (hadd : ∀ Y ∈ upq p q, ∀ s t : ℝ,
      at' (NormedSpace.exp ((s + t) • φ Y)) = at' (NormedSpace.exp (s • φ Y)) * at' (NormedSpace.exp (t • φ Y)))
    (hzero : ∀ Y ∈ upq p q, at' (NormedSpace.exp ((0 : ℝ) • φ Y)) = 1)
    (hder : ∀ Y ∈ upq p q, ∀ P, ∃ P', κ P' = a Y (κ P) + ((c : ℂ) * Y.trace) • κ P ∧
      ∀ g z, HasDerivAt (fun t : ℝ => ρ (g * at' (NormedSpace.exp (t • φ Y))) (pt P) z) (ρ g (pt P') z) 0) :
    Side (fun g F => ρ (at' g) F) pt κ φ c a := by sorry
