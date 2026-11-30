-- Prove2me | Theorems.hex_b5.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_Lc_d2c24030a0df
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_Lc_d2c24030a0df
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:42.810058+00:00
-- url     : https://prove2.me/theorems/b5427f59-bc08-50a7-a216-99e2089eb932
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line is Multi Homog Lc d2c24030a0df: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line is Multi Homog Lc d2c24030a0df
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line is Multi Homog Lc d2c24030a0df construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line is Multi Homog Lc d2c24030a0df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L185-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L185-L198

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_Lc_d2c24030a0df (j : Fin 2) : IsMultiHomog (Lc j) (fun _ : Unit => 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjLine».«isMultiHomog_Lc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_Lc_d2c24030a0df
