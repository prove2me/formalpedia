-- Prove2me | Theorems.hex_64.hex_29.Thm_GlobalTheory_PlaceInd_exists_epsOff_mul_mem
-- name    : GlobalTheory.PlaceInd.exists_epsOff_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:19:23.490088+00:00
-- url     : https://prove2.me/theorems/6429d99a-1b75-5f9b-9376-df11fa8549b4
-- title:
--   Place Ind: exists eps Off mul mem
-- statement:
--   The Place Ind construction uses the exists eps Off mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicGLInductionOverPlaces.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicGLInductionOverPlaces.lean#L44-L58

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruenceElementDecompose
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Definitions.hex_62.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicGLInductionOverPlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open TensorProduct
open GlobalTheory GlobalTheory.PlaceInd
open GlobalTheory.IdemSplit GlobalTheory.CongSplit GlobalTheory.InertUmax
variable (L : Type) [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.PlaceInd.exists_epsOff_mul_mem (z : AL L) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield L))), epsOff L T * z ∈ ALint L := by sorry
