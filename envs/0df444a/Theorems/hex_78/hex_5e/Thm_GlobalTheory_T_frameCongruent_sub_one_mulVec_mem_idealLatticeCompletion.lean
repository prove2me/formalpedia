-- Prove2me | Theorems.hex_78.hex_5e.Thm_GlobalTheory_T_frameCongruent_sub_one_mulVec_mem_idealLatticeCompletion
-- name    : GlobalTheory.T.frameCongruent_sub_one_mulVec_mem_idealLatticeCompletion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:12:46.103884+00:00
-- url     : https://prove2.me/theorems/785e7e50-6a5d-50c1-ad4c-ea5b9d132ef8
-- title:
--   T: frame Congruent sub one mul Vec mem ideal Lattice Completion
-- statement:
--   The T construction uses the frame Congruent sub one mul Vec mem ideal Lattice Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameCongruentSubOneMulVecMemIdealLatticeCompletStatement.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameCongruentSubOneMulVecMemIdealLatticeCompletStatement.lean#L21-L28

import Mathlib
import Definitions.hex_4e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameCongruentSubOneMulVecMemIdealLatticeComplet
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_80.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralBasisCompletion
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLatti
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOffStatement
import Definitions.hex_25.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameCongruentSubOneMulVecMemIdealLatticeCompletStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameCongruent_sub_one_mulVec_mem_idealLatticeCompletion : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : GlobalTheory.FinPl.SplitPt D k) (S : HSp D) (L : GlobalTheory.FinPl.Lat S) (n : Type) [Fintype n] [DecidableEq n] (β : GlobalTheory.FinPl.Frame p S n),
  β.IsLat L (Submodule.pi Set.univ fun _ : n => (1 : Submodule 𝒪[k] k)) → ∀ (𝔪 : Ideal (𝓞 D.host.E)) (d : ℕ),
  (∃ m ∈ 𝔪, ∀ z ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ d, ∃ c ∈ 𝒪[k], (z : k) = c * p.pr (incA D ((m : 𝓞 D.host.E) : D.host.E))) →
  ∀ k₀ : GL n 𝒪[k], (∀ i j, (k₀.1 - 1) i j ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ d) →
  ∀ y : Fin S.rank → AE D, y ∈ latV S L (· = p.v) →
  (fun i => p.e * ((mt S (β.gl (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) k₀)) - 1) *ᵥ y) i) ∈ latV S (𝔪 • L) (· = p.v) := by sorry
