-- Prove2me | Theorems.hex_a7.hex_67.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_key
-- name    : GlobalTheory.CompanionTheory.SplitStandardVector.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:03.381045+00:00
-- url     : https://prove2.me/theorems/a7677f48-3c9f-5316-ac1f-f4fea0937597
-- title:
--   Split Standard Vector: key
-- statement:
--   The Split Standard Vector construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitStandardVector.lean#L281-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitStandardVector.lean#L281-L309

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Definitions.hex_da.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RamifiedQuadraticExtensionUniformizer
import Definitions.hex_43.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuationStatement
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Definitions.hex_ee.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitStandardVector
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6f.hex_9b.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitStandardVector
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SplitStandardVector.key (hd : Module.finrank ℚ K = 2) (D : Dat) (DK : DatK K) (hbc : IsBC D DK)
    (c : HeckeCharacter K) (v : Pl) (hv : v ∉ D.bad) (hw : Th.Unr c v)
    (Wt : GL (Fin 2) (Qv v) → ℂ) (hth : Th.StdTh c v Wt) :
    ∃ y : Fin 2 → ℂˣ, (∀ j, ‖((y j : ℂˣ) : ℂ)‖ = 1) ∧
      (∀ g, Wt g = Spherical.sphericalWhittaker (Circle.coeHom.compAddChar (GP.psiF v)⁻¹) y g) ∧
      ∀ s : ℂ, lfV DK c v s = ∏ i : Fin 3, ∏ j : Fin 2, (1 - ((![D.ν v (unifUnit (Qv v)), 1, (D.ν v (unifUnit (Qv v)))⁻¹] : Fin 3 → ℂˣ) i : ℂ) * ((y j : ℂˣ) : ℂ) * (residueCard (Qv v) : ℂ) ^ (-s))⁻¹ ∧
        lfV DK c⁻¹ v s = ∏ i : Fin 3, ∏ j : Fin 2, (1 - ((![D.ν v (unifUnit (Qv v)), 1, (D.ν v (unifUnit (Qv v)))⁻¹] : Fin 3 → ℂˣ) i : ℂ) * (((y j)⁻¹ : ℂˣ) : ℂ) * (residueCard (Qv v) : ℂ) ^ (-s))⁻¹ := by sorry
