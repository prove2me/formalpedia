-- Prove2me | Theorems.hex_c1.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:53.043671+00:00
-- url     : https://prove2.me/theorems/c1e13c55-0ef0-4de6-8cf9-69ce50b692d3
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P red X 53178d8c0400: P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P red X 53178d8c0400
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P red X 53178d8c0400 construction uses the P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P red X 53178d8c0400 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L29-L30

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400 (i : Fin n) : red n F (X ⟨(), i⟩) = X i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«SectionCycleModP».«red_X» := P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400
