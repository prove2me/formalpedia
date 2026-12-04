-- Prove2me | Theorems.hex_97.hex_81.Thm_GlobalTheory_ArchRec_JointTransfer_isHarm_iff
-- name    : GlobalTheory.ArchRec.JointTransfer.isHarm_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:24.413179+00:00
-- url     : https://prove2.me/theorems/97813f5d-5831-5d43-9fb4-5918508ef9d8
-- title:
--   Joint Transfer: is Harm iff
-- statement:
--   The Joint Transfer construction uses the is Harm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockJointHarmonicVectorsIffPolynomials.lean#L139-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockJointHarmonicVectorsIffPolynomials.lean#L139-L156

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.JointTransfer
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {ι σ Z : Type}
  {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  {κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ} {p q : ℕ} {a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
  {c : ℚ} {br : Bool} {e : Ix p q ≃ Fin V.rank}

theorem GlobalTheory.ArchRec.JointTransfer.isHarm_iff (hs : SignCompat (M.ε τ) e) (hl : phiFr (M.fr τ) br e '' upq p q = lieAt V τ)
    (hA : Side A pt κ (phiFr (M.fr τ) br e) c a) (hκ : Graded κ) (d : ℕ) (P : MvPolynomial ι ℂ) :
    IsHarm M τ A pt d P ↔ (κ P).IsHomogeneous d ∧ ∀ Y ∈ pR p q, (a Y (κ P)).IsHomogeneous (d + 2) := by sorry
