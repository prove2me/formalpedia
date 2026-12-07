-- Prove2me | Theorems.hex_94.hex_9c.Thm_GlobalTheory_CompanionTheory_RSNonvanish_section_zero
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.section_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:50.803827+00:00
-- url     : https://prove2.me/theorems/949cdc43-1d73-5eed-a703-6aa0407d8ee3
-- title:
--   RSNonvanish: section zero
-- statement:
--   The RSNonvanish construction uses the section zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L243-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L243-L275

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.section_zero {L : ℤ} (hL : 1 ≤ L) {κ : GL (Fin 2) F} (hκ : κ ∈ integralGL F 2)
    (hy : κ 1 0 ∉ valBall F L) (c : Fˣ →* ℂˣ) (s : ℂ) :
    GodementSectionLocal.localSection c c⁻¹ s (boxI L) κ = 0 := by sorry
