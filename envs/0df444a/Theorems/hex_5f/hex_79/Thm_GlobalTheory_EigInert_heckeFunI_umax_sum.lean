-- Prove2me | Theorems.hex_5f.hex_79.Thm_GlobalTheory_EigInert_heckeFunI_umax_sum
-- name    : GlobalTheory.EigInert.heckeFunI_umax_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:39:14.699279+00:00
-- url     : https://prove2.me/theorems/5f796d8e-5bac-5020-baba-4db687fbecf3
-- title:
--   Eig Inert: hecke Fun I umax sum
-- statement:
--   The Eig Inert construction uses the hecke Fun I umax sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaEigenCompatibilitySecond.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaEigenCompatibilitySecond.lean#L31-L38

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertSatakeParametersEqOfIso
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsSplitPlaceOfInertOverRealSubfieldStatement
import Definitions.hex_63.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInertLocalDatumAtInertPlaceStatement
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorEigenGoodPlaceFirstStatement
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorEigenGoodPlaceSecondStatement
import Definitions.hex_df.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterSphericalInertPlaceStatement
import Definitions.hex_8f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicFixedVectorIsSatakeEigenInertPlaceStatement
import Definitions.hex_dc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeTransformEqOfUnramifiedBaseChangeEqStatement
import Definitions.hex_25.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilitySecond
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

theorem GlobalTheory.EigInert.heckeFunI_umax_sum {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)} (Dv : InertDatum L n v w)
    (h : Formalism.UG.GU Dv.σw n → ℂ) (hh : h ∈ Formalism.UG.Hecke ℂ (Formalism.UG.KU Dv.σw n)) :
    ∃ (C : Finset (GAf L n ⧸ Umax L n)) (a : GAf L n ⧸ Umax L n → ℂ) (x : GAf L n ⧸ Umax L n → GAf L n),
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (φ : GAf L n → W),
        heckeFunI L n (Umax L n) Dv h φ = ∑ c ∈ C, a c • NG.rt L n (x c) φ := by sorry
