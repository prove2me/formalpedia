-- Prove2me | Theorems.hex_c5.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
-- name    : P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:40.32195+00:00
-- url     : https://prove2.me/theorems/c5ae9327-c236-59eb-9c1d-912c8c431c9e
-- title:
--   P2 M Ground Theory Heights  Heights complex Fibre Ideal is Radical 04baf0d38c1f: P2 M Ground Theory Heights  Heights complex Fibre Ideal is Radical 04baf0d38c1f
-- statement:
--   The P2 M Ground Theory Heights  Heights complex Fibre Ideal is Radical 04baf0d38c1f construction uses the P2 M Ground Theory Heights  Heights complex Fibre Ideal is Radical 04baf0d38c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConePtsIntegral.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConePtsIntegral.lean#L16-L29

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_75.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChart
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_a9.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRadicalBaseChange
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar ptsIntegral ptsIntegralAt pot)

theorem P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f {n d : ℕ} {P : Ideal (MRing (PBlk n))} (hP : IsArithVar P d) :
    (complexFibreIdeal P).IsRadical := by sorry

alias «GroundTheory».«Heights₂».«Heights».«complexFibreIdeal_isRadical» := P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
