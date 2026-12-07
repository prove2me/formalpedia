-- Prove2me | Theorems.hex_bb.hex_5e.Thm_GlobalTheory_CompanionTheory_RSZeta_lowW_dg
-- name    : GlobalTheory.CompanionTheory.RSZeta.lowW_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:26.022942+00:00
-- url     : https://prove2.me/theorems/bb5e3d83-d8d5-5765-8ee5-9636f4ad4a6d
-- title:
--   RSZeta: low W dg
-- statement:
--   The RSZeta construction uses the low W dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L48-L52

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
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
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.lowW_dg {H : G2 → ℂ} (hH : Aut H) (σ : ℝ) {z : Jd} (hz : md z ^ 2 = 1 / 2) (g : G2) :
    lowW H σ (dg2 z z * g) = ENNReal.ofReal ((1 / 2 : ℝ) ^ σ) * lowW H σ g := by sorry
