-- Prove2me | Theorems.hex_5b.hex_45.Thm_GlobalTheory_CompanionTheory_LFUDom_integral_eq_measure_mul_sum_cosets
-- name    : GlobalTheory.CompanionTheory.LFUDom.integral_eq_measure_mul_sum_cosets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:50.247762+00:00
-- url     : https://prove2.me/theorems/5b45299f-0a69-5b26-89fc-94215c09d3c4
-- title:
--   LFUDom: integral eq measure mul sum cosets
-- statement:
--   The LFUDom construction uses the integral eq measure mul sum cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRightCosetDecomposition.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRightCosetDecomposition.lean#L12-L19

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_29.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralSumCosets
import Definitions.hex_c3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecomposition
import Theorems.hex_52.hex_7f.Thm_UpperTheory_Reformulated_B_IntegralSumCosets_integral_eq_measure_mul_sum_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom

theorem GlobalTheory.CompanionTheory.LFUDom.integral_eq_measure_mul_sum_cosets :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] (K : Subgroup G),
  IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ (ι : Type) (R : ι → G) (S : Finset ι) (f : G → ℂ),
  (∀ a b, R a * (R b)⁻¹ ∈ K → a = b) → (∀ κ ∈ K, ∀ g, f (κ * g) = f g) →
  (∀ g, f g ≠ 0 → ∃ a ∈ S, g * (R a)⁻¹ ∈ K) →
  ∫ g, f g ∂μ = ((μ.real (K : Set G) : ℝ) : ℂ) * ∑ a ∈ S, f (R a) := by sorry
