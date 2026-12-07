-- Prove2me | Theorems.hex_7e.hex_24.Thm_GlobalTheory_CompanionTheory_RSNonvanish_slice_low
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.slice_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:49.190703+00:00
-- url     : https://prove2.me/theorems/7e2424a1-15d3-5031-bd86-1834c27a8a5f
-- title:
--   RSNonvanish: slice low
-- statement:
--   The RSNonvanish construction uses the slice low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L190-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L190-L209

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

theorem GlobalTheory.CompanionTheory.RSNonvanish.slice_low {L : ℤ} (hL : 1 ≤ L) {y : F} (hy : y ∈ valBall F L) (t : F) :
    GodementSectionLocal.slice (boxI L) (low y) t = Set.indicator {t : F | t - 1 ∈ valBall F L} 1 t := by sorry
