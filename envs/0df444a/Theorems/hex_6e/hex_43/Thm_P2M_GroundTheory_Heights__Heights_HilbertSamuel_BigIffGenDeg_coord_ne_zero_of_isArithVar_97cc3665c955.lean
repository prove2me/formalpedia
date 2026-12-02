-- Prove2me | Theorems.hex_6e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:08:42.199819+00:00
-- url     : https://prove2.me/theorems/6e43b268-40c2-54ee-a3ea-c815c0d9d392
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg coord ne zero of is Arith Var 97cc3665c955: P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg coord ne zero of is Ar
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg coord ne zero of is Arith Var 97cc3665c955 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg coord ne zero of is Arith Var 97cc3665c955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L26-L32

import Mathlib
import Definitions.hex_56.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BigIffGenDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955 {y : (Σ k, ι k) → Ω} {d : ℕ} (h : IsArithVar (mCoordIdeal y) d) :
    ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BigIffGenDeg».«coord_ne_zero_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
