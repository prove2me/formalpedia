-- Prove2me | Theorems.hex_ad.hex_84.Thm_GlobalTheory_ArtinTransfer_isPlaceOver_under
-- name    : GlobalTheory.ArtinTransfer.isPlaceOver_under
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:47.047898+00:00
-- url     : https://prove2.me/theorems/ad846157-d340-553a-b831-cab751745ce2
-- title:
--   Artin Transfer: is Place Over under
-- statement:
--   The Artin Transfer construction uses the is Place Over under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TransferEqOfIsOpenKer.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TransferEqOfIsOpenKer.lean#L52-L55

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferEqOfIsOpenKer
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_8a.hex_bd.Thm_UpperTheory_V_Base_range_galEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.ArtinTransfer
open scoped Pointwise
open UpperTheory.V.Base (galOf galEmb galEmbTop range_galEmb galEmb_mem)
open Formalism.L2.Host (IsUnitAt IsUnifAt aboveF)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap finiteCompletionMap infiniteAdeleMap)
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
variable [Algebra K L] [IsScalarTower K L Ω]

theorem GlobalTheory.ArtinTransfer.isPlaceOver_under {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 L)}
    (h : IsPlaceOver A w) : IsPlaceOver A (w.under (𝓞 K)) := by sorry
