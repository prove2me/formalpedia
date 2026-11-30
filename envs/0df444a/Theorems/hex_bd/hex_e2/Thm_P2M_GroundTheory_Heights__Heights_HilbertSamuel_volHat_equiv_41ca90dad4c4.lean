-- Prove2me | Theorems.hex_bd.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_volHat_equiv_41ca90dad4c4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_volHat_equiv_41ca90dad4c4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:00.572888+00:00
-- url     : https://prove2.me/theorems/bde29adf-6d2a-5b86-b51a-10d5c0d32115
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel vol Hat equiv 41ca90dad4c4: P2 M Ground Theory Heights  Heights Hilbert Samuel vol Hat equiv 41ca90dad4c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel vol Hat equiv 41ca90dad4c4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel vol Hat equiv 41ca90dad4c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L78-L80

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_volHat_equiv_41ca90dad4c4 (y : (Σ k, ι k) → Ω) (A : HermLine ι) (D : ℕ) :
    IndefiniteRowSideFullHecke.HilbertSamuel.volHat y A D = arVolP (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) 1 D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«volHat».«equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_volHat_equiv_41ca90dad4c4
