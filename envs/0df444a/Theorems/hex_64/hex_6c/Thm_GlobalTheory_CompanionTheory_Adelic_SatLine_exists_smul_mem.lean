-- Prove2me | Theorems.hex_64.hex_6c.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_smul_mem
-- name    : GlobalTheory.CompanionTheory.Adelic.SatLine.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:16:29.056323+00:00
-- url     : https://prove2.me/theorems/646ca350-f92c-4055-a8d8-9946425b6692
-- title:
--   Sat Line: exists smul mem
-- statement:
--   The Sat Line construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealLineLatticeIndex.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealLineLatticeIndex.lean#L20-L23

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Theorems.hex_a6.hex_f3.Thm_UpperTheory_Reformulated_B_P6_r03a_GlobalTheory_CompanionTheory_Adelic_SatLine_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Adelic.SatLine.exists_smul_mem (M : Submodule (𝓞 K) (Fin n → K)) {x : Fin n → K}
    (hx : x ∈ Submodule.span K (M : Set (Fin n → K))) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ c • x ∈ M := by sorry
