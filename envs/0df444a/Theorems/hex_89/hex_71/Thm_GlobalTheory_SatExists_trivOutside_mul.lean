-- Prove2me | Theorems.hex_89.hex_71.Thm_GlobalTheory_SatExists_trivOutside_mul
-- name    : GlobalTheory.SatExists.trivOutside_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:50:12.272144+00:00
-- url     : https://prove2.me/theorems/897121f4-26eb-5848-836b-885211412fdd
-- title:
--   Sat Exists: triv Outside mul
-- statement:
--   The Sat Exists construction uses the triv Outside mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSatakeParameterAtInertPlaceOfSpherical.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSatakeParameterAtInertPlaceOfSpherical.lean#L34-L38

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_ff.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruenceElementDecomposeStatement
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorPreservesRightTranslationStablStatement
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorPreservesLevelInvariantsStatement
import Definitions.hex_8d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorCompSphericalConvolutionStatement
import Definitions.hex_cc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorSphericalUnitEqIdStatement
import Definitions.hex_0d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorBilinearStatement
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterAtInertPlaceOfSpherical
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5e.hex_4a.Thm_GlobalTheory_SatInd_CosetFin_trivOutside_mul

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
open Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.SatExists
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.SatExists.trivOutside_mul {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {x y : GAf L n}
    (hx : TrivOutside {v} x) (hy : TrivOutside {v} y) : TrivOutside {v} (x * y) := by sorry
