-- Prove2me | Theorems.hex_93.hex_5e.Thm_GlobalTheory_SchurExt_Parts_L_smooth
-- name    : GlobalTheory.SchurExt.Parts.L_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:24:57.656425+00:00
-- url     : https://prove2.me/theorems/935eacf1-8256-5219-9a4f-a4671a9b8689
-- title:
--   Parts: L smooth
-- statement:
--   The Parts construction uses the L smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWhittakerBumpExtensionSchurComplement.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWhittakerBumpExtensionSchurComplement.lean#L72-L72

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothWhittakerBumpAdelicGLStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtensionStatement
import Definitions.hex_12.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApplyStatement
import Definitions.hex_96.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsUpperUnitriangularGenericCharStatement
import Definitions.hex_5b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsOnSupportedAtPlacesStatement
import Definitions.hex_5b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGLStatement
import Definitions.hex_47.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOneStatement
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionSmoothRightInvariant
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWhittakerBumpExtensionSchurComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open GlobalTheory.SchurExt
open scoped Topology
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.Parts

theorem GlobalTheory.SchurExt.Parts.L_smooth : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ) (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ), (∀ g, ContDiffOn ℝ ∞ (chart β g) (invSet E (m + 1))) → (∀ g, ContDiffOn ℝ ∞ (chart b₁ g) (invSet E (r + 1))) → (∃ C : Set (GA E (r + 1)), IsCompact C ∧ ∀ p, b₁ p ≠ 0 → ∃ u ∈ GlobalTheory.JSW.NA E (r + 1), u⁻¹ * p ∈ C) → ContDiff ℝ ∞ χ → ∀ g, ContDiffOn ℝ ∞ (chart (schurF β b₁ χ) g) (invSet E (m + r + 1 + 1)) := by sorry
