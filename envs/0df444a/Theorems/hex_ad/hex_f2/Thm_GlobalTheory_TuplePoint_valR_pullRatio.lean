-- Prove2me | Theorems.hex_ad.hex_f2.Thm_GlobalTheory_TuplePoint_valR_pullRatio
-- name    : GlobalTheory.TuplePoint.valR_pullRatio
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:53:16.815705+00:00
-- url     : https://prove2.me/theorems/adf201ed-f810-5767-9d44-fdd34820e441
-- title:
--   Tuple Point: val R pull Ratio
-- statement:
--   The Tuple Point construction uses the val R pull Ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L215-L218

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
variable {η : Sp L ⟶ X} {π : X ⟶ PSpace o r} (hπ : η ≫ π = point o t ht)
include hπ

theorem GlobalTheory.TuplePoint.valR_pullRatio {W : X.Opens} (hW : ⊤ ≤ η ⁻¹ᵁ W) {i : Fin (r + 1)}
    (hi : W ≤ π ⁻¹ᵁ chart o r i) (j : Fin (r + 1)) :
    valR η W (pullRatio π W i hi j) = t j / t i := by sorry
