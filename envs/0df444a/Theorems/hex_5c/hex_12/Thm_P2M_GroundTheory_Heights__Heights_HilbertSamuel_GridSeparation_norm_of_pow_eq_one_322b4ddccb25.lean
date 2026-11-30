-- Prove2me | Theorems.hex_5c.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GridSeparation_norm_of_pow_eq_one_322b4ddccb25
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GridSeparation_norm_of_pow_eq_one_322b4ddccb25
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:38.859632+00:00
-- url     : https://prove2.me/theorems/5c1222eb-e96d-5d32-9b13-96eac90abec3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Grid Separation norm of pow eq one 322b4ddccb25: P2 M Ground Theory Heights  Heights Hilbert Samuel Grid Separation norm of pow eq one 322b4ddccb25
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Grid Separation norm of pow eq one 322b4ddccb25 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Grid Separation norm of pow eq one 322b4ddccb25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGridSeparation.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGridSeparation.lean#L31-L32

import Mathlib
import Definitions.hex_61.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGridSeparation
import Definitions.hex_bf.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRootGridLower
import Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
import Definitions.hex_dc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBound
import Definitions.hex_62.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGridSeparation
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GridSeparation

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GridSeparation_norm_of_pow_eq_one_322b4ddccb25 {m : ℕ} (hm : 0 < m) {x : ℂ} (hx : x ^ m = 1) : ‖x‖ = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GridSeparation».«norm_of_pow_eq_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GridSeparation_norm_of_pow_eq_one_322b4ddccb25
