-- Prove2me | Theorems.hex_90.hex_ec.Thm_GlobalTheory_RatLat_smul_pairA
-- name    : GlobalTheory.RatLat.smul_pairA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:33.451587+00:00
-- url     : https://prove2.me/theorems/90ec71d6-dcd6-53ef-87c9-3c0816364dc1
-- title:
--   Rat Lat: smul pair A
-- statement:
--   The Rat Lat construction uses the smul pair A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatticeOfRationalMemCompletionAllPlaces.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatticeOfRationalMemCompletionAllPlaces.lean#L128-L130

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_81.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLatticeOfRationalMemCompletionAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt intAt latV latA)
noncomputable section
open GlobalTheory GlobalTheory.RatLat
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.RatLat.smul_pairA {F : Type} [Field F] [NumberField F] (f : F) (α : Af F) :
    f • pairA F 0 α = pairA F 0 (f • α) := by sorry
