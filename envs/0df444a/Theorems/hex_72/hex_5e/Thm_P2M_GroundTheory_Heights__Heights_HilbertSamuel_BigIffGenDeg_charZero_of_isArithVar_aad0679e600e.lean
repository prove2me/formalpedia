-- Prove2me | Theorems.hex_72.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:17.971056+00:00
-- url     : https://prove2.me/theorems/725e4a1c-5405-5abc-bdea-390b416efd42
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg char Zero of is Arith Var aad0679e600e: P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg char Zero of is Arith Var
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg char Zero of is Arith Var aad0679e600e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg char Zero of is Arith Var aad0679e600e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L18-L24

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e {y : (Σ k, ι k) → Ω} {d : ℕ} (h : IsArithVar (mCoordIdeal y) d) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BigIffGenDeg».«charZero_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
