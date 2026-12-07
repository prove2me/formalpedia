-- Prove2me | Theorems.hex_db.hex_5d.Thm_GlobalTheory_CompanionTheory_RankinStepC_reps_eq
-- name    : GlobalTheory.CompanionTheory.RankinStepC.reps_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:10.947115+00:00
-- url     : https://prove2.me/theorems/db5d46cb-dbb1-5a0a-a117-85b84b9f60f1
-- title:
--   Rankin Step C: reps eq
-- statement:
--   The Rankin Step C construction uses the reps eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L96-L102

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

theorem GlobalTheory.CompanionTheory.RankinStepC.reps_eq {ϖ : Fˣ} {B : Finset F} (h : Reps ϖ B) {b b' : F} (hb : b ∈ B) (hb' : b' ∈ B)
    (hv : valuation F (b - b') ≤ Pv F) : b = b' := by sorry
