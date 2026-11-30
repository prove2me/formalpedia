-- Prove2me | Theorems.hex_67.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VerticalTwistGenDeg_intNum_snoc_eq_zero_603a3cf1bc45
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VerticalTwistGenDeg_intNum_snoc_eq_zero_603a3cf1bc45
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:55:40.5867+00:00
-- url     : https://prove2.me/theorems/67165d66-851a-5b4d-8057-ff39a7917aa3
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vertical Twist Gen Deg int Num snoc eq zero 603a3cf1bc45: P2 M Ground Theory Heights  Heights Lower Bound Free Vertical Twist Gen Deg int Num snoc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vertical Twist Gen Deg int Num snoc eq zero 603a3cf1bc45 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vertical Twist Gen Deg int Num snoc eq zero 603a3cf1bc45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVerticalTwistGenDeg.lean#L15-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVerticalTwistGenDeg.lean#L15-L93

import Mathlib
import Definitions.hex_50.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVerticalTwistGenDeg
import Definitions.hex_33.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PVerticalGenericDeg
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_0a.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVerticalTwistGenDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.LowerBoundFree.VerticalTwistGenDeg
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VerticalTwistGenDeg_intNum_snoc_eq_zero_603a3cf1bc45 {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {n p : ℕ} {b : K → ℤ} {f g : MRing ι}
    (hP : IsArithVar P (n + 1 + 1)) (hp : p.Prime) (hV : IsVerticalDivisorAt P p b f g)
    (L : Fin n → K → ℤ) :
    NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ)))
      (Fin.snoc (α := fun _ => K → ℤ) L b) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VerticalTwistGenDeg».«intNum_snoc_eq_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VerticalTwistGenDeg_intNum_snoc_eq_zero_603a3cf1bc45
