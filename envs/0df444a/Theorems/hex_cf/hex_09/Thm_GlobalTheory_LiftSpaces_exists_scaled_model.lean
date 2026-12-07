-- Prove2me | Theorems.hex_cf.hex_09.Thm_GlobalTheory_LiftSpaces_exists_scaled_model
-- name    : GlobalTheory.LiftSpaces.exists_scaled_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:18.741113+00:00
-- url     : https://prove2.me/theorems/cf095054-fef0-5ec5-a0fa-166f9662f83b
-- title:
--   Lift Spaces: exists scaled model
-- statement:
--   The Lift Spaces construction uses the exists scaled model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLiftSpacesOverDefiniteForms.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLiftSpacesOverDefiniteForms.lean#L17-L42

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_57.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftHilbertModelInjectiveContainsGoodFormsStatement
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevelStatement
import Definitions.hex_30.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftDefiniteFormsEqUnitaryFormsClassSumPairingStatement
import Definitions.hex_a0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeRestrictionInjectiveOnMultiplicityStatement
import Definitions.hex_49.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodFormsNonisomorphicTypePartsInfEqBotStatement
import Definitions.hex_0f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftSpacesOverDefiniteForms
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section

theorem GlobalTheory.LiftSpaces.exists_scaled_model {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H) (n : ℕ) (hn : Module.finrank ℂ S = n) (a : ℝ) (ha : 0 < a) :
    ∃ E : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H, Function.Injective E ∧ LinearMap.range E = S ∧
      (∀ x, ‖E x‖ ^ 2 = a * ‖x‖ ^ 2) ∧ ∀ x x', ⟪E x, E x'⟫_ℂ = (a : ℂ) * ⟪x, x'⟫_ℂ := by sorry
