-- Prove2me | Theorems.hex_62.hex_2a.Thm_GlobalTheory_StabFnLev_alg_sub
-- name    : GlobalTheory.StabFnLev.alg_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:05:46.356318+00:00
-- url     : https://prove2.me/theorems/622a6208-c70b-5f15-9ab8-e2ae2523f981
-- title:
--   Stab Fn Lev: alg sub
-- statement:
--   The Stab Fn Lev construction uses the alg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceComponentKeepsLevelFunctional.lean#L103-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceComponentKeepsLevelFunctional.lean#L103-L187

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
import Theorems.hex_0a.hex_64.Thm_GlobalTheory_BadShare_Basic_alg_sub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.StabFnLev.alg_sub (τ : Rg →+* Rg) (S : Subring Rg) (π π' : Rg) (i0 : ι) (M : GL ι Rg)
    (hU : ∀ r s, ((M⁻¹ : GL ι Rg) : Matrix ι ι Rg) r s = τ ((M : Matrix ι ι Rg) s r))
    (hU' : ∀ r s, (M : Matrix ι ι Rg) r s = τ (((M⁻¹ : GL ι Rg) : Matrix ι ι Rg) s r))
    (hτ : ∀ x ∈ S, τ x ∈ S) (hτπ : τ π = π') (hint : ∀ r s, (M : Matrix ι ι Rg) r s ∈ S)
    (hcop : ∃ c ∈ S, ∃ d ∈ S, π * c + π' * d = 1)
    (hrow : ∀ s, ∃ c ∈ S, (M : Matrix ι ι Rg) i0 s - (1 : Matrix ι ι Rg) i0 s = π * c)
    (y : ι → Rg) (hy : ∀ r, r ≠ i0 → y r ∈ S) (hy0 : π' * y i0 ∈ S) :
    (∀ r, ((M : Matrix ι ι Rg) *ᵥ y - y) r ∈ S) ∧ ∃ c ∈ S, ((M : Matrix ι ι Rg) *ᵥ y - y) i0 = π * c := by sorry
