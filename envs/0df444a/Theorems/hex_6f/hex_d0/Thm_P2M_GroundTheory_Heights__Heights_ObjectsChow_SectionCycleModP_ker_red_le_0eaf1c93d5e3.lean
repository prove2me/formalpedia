-- Prove2me | Theorems.hex_6f.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:39.087155+00:00
-- url     : https://prove2.me/theorems/6fd0c504-2ec4-53f4-8c2f-4003ccdc3250
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P ker red le 0eaf1c93d5e3: P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P ker red le 0eaf1c93d5e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P ker red le 0eaf1c93d5e3 construction uses the P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P ker red le 0eaf1c93d5e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L37-L54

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

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3 {p : ℕ} (hp : p.Prime) (hpF : ((p : ℤ) : F) = 0) {W : Ideal (MRing (PBlk n))}
    (hW : C (p : ℤ) ∈ W) : RingHom.ker (red n F) ≤ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«SectionCycleModP».«ker_red_le» := P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3
