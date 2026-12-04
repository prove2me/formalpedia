-- Prove2me | Theorems.hex_89.hex_87.Thm_GlobalTheory_ArchRec_SideAt_mem_wtSub
-- name    : GlobalTheory.ArchRec.SideAt.mem_wtSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:23:08.54308+00:00
-- url     : https://prove2.me/theorems/8987cc95-fff6-54bb-aa29-10635ddf1e3e
-- title:
--   Side At: mem wt Sub
-- statement:
--   The Side At construction uses the mem wt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsRealPlaceActAsFockPolynomials.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsRealPlaceActAsFockPolynomials.lean#L51-L54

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

theorem GlobalTheory.ArchRec.SideAt.mem_wtSub {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (a : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (μ : Ix p q → ℚ) (v : V) : v ∈ wtSub a μ ↔ ∀ j, a (Eab j j) v = ((μ j : ℚ) : ℂ) • v := by sorry
