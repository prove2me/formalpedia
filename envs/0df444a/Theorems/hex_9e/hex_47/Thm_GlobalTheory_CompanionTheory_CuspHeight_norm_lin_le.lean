-- Prove2me | Theorems.hex_9e.hex_47.Thm_GlobalTheory_CompanionTheory_CuspHeight_norm_lin_le
-- name    : GlobalTheory.CompanionTheory.CuspHeight.norm_lin_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:29.95618+00:00
-- url     : https://prove2.me/theorems/9e47fd3a-e86b-555a-8274-4146170f8f52
-- title:
--   Cusp Height: norm lin le
-- statement:
--   The Cusp Height construction uses the norm lin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L98-L114

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight

theorem GlobalTheory.CompanionTheory.CuspHeight.norm_lin_le (p q : ℤ) (τ : ℍ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 0 < τ.im) :
    ‖(p : ℂ) * (τ : ℂ) + q‖ ≤ ((|p| + |q| : ℤ) : ℝ) * (1 + τ.im) := by sorry
