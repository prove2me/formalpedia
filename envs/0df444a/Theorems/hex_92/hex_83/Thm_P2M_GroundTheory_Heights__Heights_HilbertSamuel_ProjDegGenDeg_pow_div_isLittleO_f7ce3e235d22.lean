-- Prove2me | Theorems.hex_92.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_pow_div_isLittleO_f7ce3e235d22
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_pow_div_isLittleO_f7ce3e235d22
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:53.626847+00:00
-- url     : https://prove2.me/theorems/92831545-3973-5d40-ba51-159aba57c67f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Deg Gen Deg pow div is Little O f7ce3e235d22: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Deg Gen Deg pow div is Little O f7ce3e235d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Deg Gen Deg pow div is Little O f7ce3e235d22 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Deg Gen Deg pow div is Little O f7ce3e235d22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjDegGenDeg.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjDegGenDeg.lean#L29-L34

import Mathlib
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_7e.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ChooseLePowDivFactorial
import Definitions.hex_af.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjDegGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjDegGenDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_pow_div_isLittleO_f7ce3e235d22 (D : ℕ) :
    (fun n : ℕ => (n : ℝ) ^ D / (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjDegGenDeg».«pow_div_isLittleO» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_pow_div_isLittleO_f7ce3e235d22
