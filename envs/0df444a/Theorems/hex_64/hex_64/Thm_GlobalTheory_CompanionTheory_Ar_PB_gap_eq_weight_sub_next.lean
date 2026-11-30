-- Prove2me | Theorems.hex_64.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_gap_eq_weight_sub_next
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gap_eq_weight_sub_next
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:46.543068+00:00
-- url     : https://prove2.me/theorems/6464a9be-a674-4241-b7fb-b6f0ac9d1924
-- title:
--   PB: gap eq weight sub next
-- statement:
--   The PB construction uses the gap eq weight sub next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L9-L12

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_d4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EtaleAwayOfIsEtaleAtOffSubmonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.gap_eq_weight_sub_next {Ψ : Type} {N : ℕ} (lam : Ψ × Fin N → ℝ) (p : Ψ × Fin N) :
    gap lam p = lam p - if h : (p.2 : ℕ) + 1 < N then lam (p.1, ⟨(p.2 : ℕ) + 1, h⟩) else 0 := by sorry
