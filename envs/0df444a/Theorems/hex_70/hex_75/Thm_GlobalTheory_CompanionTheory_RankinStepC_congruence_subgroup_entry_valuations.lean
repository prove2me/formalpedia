-- Prove2me | Theorems.hex_70.hex_75.Thm_GlobalTheory_CompanionTheory_RankinStepC_congruence_subgroup_entry_valuations
-- name    : GlobalTheory.CompanionTheory.RankinStepC.congruence_subgroup_entry_valuations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:04.842934+00:00
-- url     : https://prove2.me/theorems/7075bdca-db28-57c3-a505-54956a4074a4
-- title:
--   Rankin Step C: congruence subgroup entry valuations
-- statement:
--   The Rankin Step C construction uses the congruence subgroup entry valuations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L183-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L183-L206

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinStepC.congruence_subgroup_entry_valuations {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) F} {d : Fˣ} (h : GammaZeroLevelMembership n x d) :
    valuation F (x 0 0) = 1 ∧ valuation F (x 1 1) = 1 ∧ valuation F (x 0 1) ≤ 1 ∧
      valuation F (x 1 0) ≤ Pv F ^ n ∧ valuation F (x 1 0) < 1 := by sorry
