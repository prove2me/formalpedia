-- Prove2me | Theorems.hex_5f.hex_58.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_anti
-- name    : GlobalTheory.CompanionTheory.RankinKernel.ePow_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:24.546729+00:00
-- url     : https://prove2.me/theorems/5f58c72e-64fb-59b8-be77-15d2b5f142d5
-- title:
--   Rankin Kernel: e Pow anti
-- statement:
--   The Rankin Kernel construction uses the e Pow anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L45-L49

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinKernel.ePow_anti {a : ℝ} (ha : a ≤ 0) {x y : F} (hy : y ≠ 0) (hx : x ≠ 0)
    (h : modulus y ≤ modulus x) : ePow a x ≤ ePow a y := by sorry
