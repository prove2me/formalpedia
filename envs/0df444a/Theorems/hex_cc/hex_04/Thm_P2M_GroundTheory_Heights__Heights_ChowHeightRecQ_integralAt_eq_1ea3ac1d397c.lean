-- Prove2me | Theorems.hex_cc.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:04:49.185435+00:00
-- url     : https://prove2.me/theorems/cc04f07b-851e-5d9a-97b0-25e10fbdd4f7
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q integral At eq 1ea3ac1d397c: P2 M Ground Theory Heights  Heights Chow Height Rec Q integral At eq 1ea3ac1d397c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q integral At eq 1ea3ac1d397c construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q integral At eq 1ea3ac1d397c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L157-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L157-L179

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c (hC : ComplexFibreCycle.Statement) (hI : ConeIntegralPts.Statement)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    {e δ : ℕ} {P : Ideal (MRing (PBlk n))} {f : MvPolynomial (Fin (e + 1) × Fin n) ℚ} {u : Fin n → ℤ}
    (hP : IsArithVar P (e + 1))
    (hf : ReciprocityTheory.ChartRestriction.G.Geo.IsChowForm (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal P) e δ
      (map (Rat.castHom ℂ) f))
    (hsf : specFirst f (fun j => (u j : ℚ)) ≠ 0) :
    cycleIntegral (ObjectsHeight.ofPointMatrix S hS)
        (fundCycle ((ObjectsChow.genericIdeal P).map (MvPolynomial.map (Rat.castHom ℂ)))) e
        (fsLog (ObjectsHeight.ofPointMatrix S hS) fun j => Rat.castHom ℂ (u j : ℚ)) =
      arInt P (IndefiniteRowSideFullHecke.ArithBezout.linForm u) (IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)
        (fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«integralAt_eq» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c
