-- Prove2me | Theorems.hex_49.hex_de.Thm_GlobalTheory_StabFnLev_alg_int
-- name    : GlobalTheory.StabFnLev.alg_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:03:50.067033+00:00
-- url     : https://prove2.me/theorems/49de7fbb-2b48-5d67-ad63-e3d4a55da099
-- title:
--   Stab Fn Lev: alg int
-- statement:
--   The Stab Fn Lev construction uses the alg int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceComponentKeepsLevelFunctional.lean#L64-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceComponentKeepsLevelFunctional.lean#L64-L101

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_19.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimes
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceComponentRingHomIntegralStatement
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralVectorsComponentIffIntegralFrameCoordStatement
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrimeStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduePairStabilizerKeepsIntegralLastCoordDivStatement
import Definitions.hex_f0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FunctionalValuesIntegralVectorsOfIntegerVectorsStatement
import Definitions.hex_8c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceComponentKeepsLevelFunctional
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdForm
open GlobalTheory GlobalTheory.StabFnLev
open Formalism.UG
variable {Rg : Type} [CommRing Rg] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.StabFnLev.alg_int (τ : Rg →+* Rg) (S : Subring Rg) (π : Rg) (i0 : ι) (M : GL ι Rg)
    (hU' : ∀ r s, (M : Matrix ι ι Rg) r s = τ (((M⁻¹ : GL ι Rg) : Matrix ι ι Rg) s r))
    (hτ : ∀ x ∈ S, τ x ∈ S) (hπ : π ∈ S) (hπu : IsUnit π)
    (hM : ∀ y : ι → Rg, (∀ r, y r ∈ S) → (∃ c ∈ S, y i0 = π * c) →
      (∀ r, ((M : Matrix ι ι Rg) *ᵥ y) r ∈ S) ∧ ∃ c ∈ S, ((M : Matrix ι ι Rg) *ᵥ y) i0 = π * c)
    (hMi : ∀ y : ι → Rg, (∀ r, y r ∈ S) → (∃ c ∈ S, y i0 = π * c) →
      (∀ r, (((M⁻¹ : GL ι Rg) : Matrix ι ι Rg) *ᵥ y) r ∈ S) ∧ ∃ c ∈ S, (((M⁻¹ : GL ι Rg) : Matrix ι ι Rg) *ᵥ y) i0 = π * c) :
    ∀ r s, (M : Matrix ι ι Rg) r s ∈ S := by sorry
