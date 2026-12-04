-- Prove2me | Theorems.hex_a0.hex_4c.Thm_Tw_HeisLatVac_lc_exists_open_ker
-- name    : Tw.HeisLatVac.lc_exists_open_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:41:49.274376+00:00
-- url     : https://prove2.me/theorems/a04c5d16-9434-50e7-9a9b-01e57e0189d5
-- title:
--   Heis Lat Vac: lc exists open ker
-- statement:
--   The Heis Lat Vac construction uses the lc exists open ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/IsLocallyConstantHeisenbergLatticeVacuumFunction.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/IsLocallyConstantHeisenbergLatticeVacuumFunction.lean#L27-L34

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacFn
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_PowTwoPowSubOneGrowth
import Definitions.hex_0b.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open Tw Tw.HeisLatVac
open _root_.GlobalTheory _root_.GlobalTheory.HeisLatVac

theorem Tw.HeisLatVac.lc_exists_open_ker {K : Type} [AddCommGroup K] [TopologicalSpace K] [NonarchimedeanAddGroup K]
    (ψ₀ : AddChar K ℂ) (hψ : Continuous ψ₀) : ∃ U₀ : OpenAddSubgroup K, ∀ t ∈ U₀, ψ₀ t = 1 := by sorry
