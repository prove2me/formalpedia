-- Prove2me | Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
-- name    : GlobalTheory.AdTh.SplitClass.projA_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:46.971055+00:00
-- url     : https://prove2.me/theorems/4a6a2b83-0832-50d5-895e-5e788022f8a5
-- title:
--   Split Class: proj A smul
-- statement:
--   The Split Class construction uses the proj A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSplitSupportProjectsVacuum.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSplitSupportProjectsVacuum.lean#L141-L144

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassicallyStatement
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumReadsMultipleClassicalVacuumStatement
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {w : E} {A B C : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn

theorem GlobalTheory.AdTh.SplitClass.projA_smul (hA : Good X w A) (c : ℂ) {φ : TF n g} (hφ : GlobalTheory.SW.IsSB φ) :
    projA X bas w A (c • φ) = c • projA X bas w A φ := by sorry
