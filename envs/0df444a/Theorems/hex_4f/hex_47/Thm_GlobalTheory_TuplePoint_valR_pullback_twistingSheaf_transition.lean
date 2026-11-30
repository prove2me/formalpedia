-- Prove2me | Theorems.hex_4f.hex_47.Thm_GlobalTheory_TuplePoint_valR_pullback_twistingSheaf_transition
-- name    : GlobalTheory.TuplePoint.valR_pullback_twistingSheaf_transition
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:54.045413+00:00
-- url     : https://prove2.me/theorems/4f47ea48-24e2-58df-8b64-5f3c6bc2b981
-- title:
--   Tuple Point: val R pullback twisting Sheaf transition
-- statement:
--   The Tuple Point construction uses the val R pullback twisting Sheaf transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L391-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L391-L407

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}

theorem GlobalTheory.TuplePoint.valR_pullback_twistingSheaf_transition {η : Sp L ⟶ X} {π : X ⟶ PSpace o r} (hπ : η ≫ π = point o t ht)
    (i j : PUnit → Fin (r + 1))
    (h : ⊤ ≤ η ⁻¹ᵁ (((O1 o r).pull π).U i ⊓ ((O1 o r).pull π).U j)) :
    valR η (((O1 o r).pull π).U i ⊓ ((O1 o r).pull π).U j) (((O1 o r).pull π).g i j).val =
      t (j PUnit.unit) / t (i PUnit.unit) := by sorry
