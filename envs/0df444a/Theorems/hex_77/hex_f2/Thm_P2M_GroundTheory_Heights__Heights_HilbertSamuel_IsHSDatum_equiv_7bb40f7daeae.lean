-- Prove2me | Theorems.hex_77.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsHSDatum_equiv_7bb40f7daeae
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsHSDatum_equiv_7bb40f7daeae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:16.895469+00:00
-- url     : https://prove2.me/theorems/77f20991-3702-4358-b46f-0feec3a65250
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Is HSDatum equiv 7bb40f7daeae: P2 M Ground Theory Heights  Heights Hilbert Samuel Is HSDatum equiv 7bb40f7daeae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Is HSDatum equiv 7bb40f7daeae construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Is HSDatum equiv 7bb40f7daeae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L101-L110

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsHSDatum_equiv_7bb40f7daeae (D : ℕ) (x : Ix κ → Ω) (m : ConeMetric ℂ (Ix κ)) :
    IsGoodDatum D x m ↔ ∃ P₀, IndefiniteRowSideFullHecke.HilbertSamuel.IsHSDatum D x m P₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IsHSDatum».«equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsHSDatum_equiv_7bb40f7daeae
