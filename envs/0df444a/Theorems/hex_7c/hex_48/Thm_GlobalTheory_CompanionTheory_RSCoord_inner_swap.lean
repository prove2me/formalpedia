-- Prove2me | Theorems.hex_7c.hex_48.Thm_GlobalTheory_CompanionTheory_RSCoord_inner_swap
-- name    : GlobalTheory.CompanionTheory.RSCoord.inner_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:05.711673+00:00
-- url     : https://prove2.me/theorems/7c48301b-4b4e-5386-82fc-b387875b8fbc
-- title:
--   RSCoord: inner swap
-- statement:
--   The RSCoord construction uses the inner swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingBottomRowOrbits.lean#L268-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingBottomRowOrbits.lean#L268-L270

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact adelicBorel)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCoord
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RSCoord.inner_swap (mK : Measure KA) [SFinite mK] (F : G2 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p : Xc, ∫⁻ k : KA, F ((eB p).1 * k.1) ∂mK ∂nu = ∫⁻ k : KA, ∫⁻ p : Xc, F ((eB p).1 * k.1) ∂nu ∂mK := by sorry
