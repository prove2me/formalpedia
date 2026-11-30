-- Prove2me | Theorems.hex_93.hex_8d.Thm_GlobalTheory_CellDec_adelicUnitriangular_mul_mem_unipotentTimesIntegral
-- name    : GlobalTheory.CellDec.adelicUnitriangular_mul_mem_unipotentTimesIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:18:00.642628+00:00
-- url     : https://prove2.me/theorems/938d6e6f-ed08-5e7a-94fe-7d75ff02354d
-- title:
--   Cell Dec: adelic Unitriangular mul mem unipotent Times Integral
-- statement:
--   The Cell Dec construction uses the adelic Unitriangular mul mem unipotent Times Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicUnitriangularMulMemUnipotentTimesIntegral.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicUnitriangularMulMemUnipotentTimesIntegral.lean#L106-L109

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CellDec
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CellDec.adelicUnitriangular_mul_mem_unipotentTimesIntegral {S : Finset (HeightOneSpectrum (𝓞 E))} {u g : GA E n} (hu : u ∈ NA E n) (hg : g ∈ C0 E n S) :
    u * g ∈ C0 E n S := by sorry
