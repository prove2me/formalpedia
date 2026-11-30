-- Prove2me | Theorems.hex_9b.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:14.17568+00:00
-- url     : https://prove2.me/theorems/9b607321-3fd8-5757-9383-23a30c9b8d0f
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Reduction Mod P ker int Cast eq bbda8c691849: P2 M Ground Theory Heights  Heights Objects Chow Reduction Mod P ker int Cast eq bbda8c691849
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Reduction Mod P ker int Cast eq bbda8c691849 construction uses the P2 M Ground Theory Heights  Heights Objects Chow Reduction Mod P ker int Cast eq bbda8c691849 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PReductionModP.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PReductionModP.lean#L19-L25

import Mathlib
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_40.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PReductionModP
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
open GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849 {F : Type} [Field F] {p : ℕ} (hp : p.Prime) (hpF : ((p : ℤ) : F) = 0) :
    RingHom.ker (Int.castRingHom F) = Ideal.span {(p : ℤ)} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«ReductionModP».«ker_intCast_eq» := P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849
