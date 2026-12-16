-- Prove2me | Theorems.hex_95.hex_db.Thm_GlobalTheory_HeightOneCompletion_exists_cdvr_of_height_eq_one
-- name    : GlobalTheory.HeightOneCompletion.exists_cdvr_of_height_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:11:03.289481+00:00
-- url     : https://prove2.me/theorems/95dbdd0e-28cc-5369-8bee-25ccc982ceb0
-- title:
--   Height One Completion: exists cdvr of height eq one
-- statement:
--   The Height One Completion construction uses the exists cdvr of height eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrOverHeightOne.lean#L33-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrOverHeightOne.lean#L33-L59

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_cc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOne
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.HeightOneCompletion
open IsLocalRing
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] _root_.GlobalTheory.CompHt.algPadicInt _root_.GlobalTheory.CompHt.algPadicField
  _root_.GlobalTheory.CompHt.towerPadic _root_.GlobalTheory.CompHt.factPadic
  _root_.GlobalTheory.PadicComplexHost.isAdicComplete
open IsLocalRing

theorem GlobalTheory.HeightOneCompletion.exists_cdvr_of_height_eq_one :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [CharZero A]
      (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
      ∃ (T : _root_.Formalism.L2.Pj.CDVR) (iT : Localization.AtPrime 𝔭.asIdeal →+* T.V),
        Function.Injective iT ∧ IsLocalHom iT := by sorry
