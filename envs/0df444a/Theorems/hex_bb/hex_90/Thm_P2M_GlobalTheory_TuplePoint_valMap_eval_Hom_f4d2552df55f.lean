-- Prove2me | Theorems.hex_bb.hex_90.Thm_P2M_GlobalTheory_TuplePoint_valMap_eval_Hom_f4d2552df55f
-- name    : P2M_GlobalTheory_TuplePoint_valMap_eval_Hom_f4d2552df55f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:11:06.889217+00:00
-- url     : https://prove2.me/theorems/bb90a053-8ec1-5e17-a6c6-789018d4aea4
-- title:
--   P2 M Global Theory Tuple Point val Map eval Hom f4d2552df55f: P2 M Global Theory Tuple Point val Map eval Hom f4d2552df55f
-- statement:
--   The P2 M Global Theory Tuple Point val Map eval Hom f4d2552df55f construction uses the P2 M Global Theory Tuple Point val Map eval Hom f4d2552df55f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L51-L61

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

theorem P2M_GlobalTheory_TuplePoint_valMap_eval_Hom_f4d2552df55f {σ : Type*} {η : Sp L ⟶ X} {f : X ⟶ Sp o}
    (hf : η ≫ f = spMap (algebraMap o L)) {W : X.Opens} (h : ⊤ ≤ η ⁻¹ᵁ W) (u : σ → Γ(X, W))
    (p : MvPolynomial σ o) :
    (valMap η W h).hom (eval₂Hom (baseRingHom f W).hom u p) =
      aeval (fun k => valR η W (u k)) p := by sorry

alias «GlobalTheory».«TuplePoint».«valMap_eval₂Hom» := P2M_GlobalTheory_TuplePoint_valMap_eval_Hom_f4d2552df55f
