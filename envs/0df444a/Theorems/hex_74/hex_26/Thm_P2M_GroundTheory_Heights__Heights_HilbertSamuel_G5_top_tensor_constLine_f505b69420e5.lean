-- Prove2me | Theorems.hex_74.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_top_tensor_constLine_f505b69420e5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_top_tensor_constLine_f505b69420e5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:06.243261+00:00
-- url     : https://prove2.me/theorems/7426baf9-ba09-5dbf-a905-2880c718ec09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 top tensor const Line f505b69420e5: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 top tensor const Line f505b69420e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 top tensor const Line f505b69420e5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 top tensor const Line f505b69420e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L68-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L68-L146

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_top_tensor_constLine_f505b69420e5 (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) → ℝ)
    (hI : IsIntersectionFamily I) (P : Ideal (MRing ι)) (D : ℕ) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ℝ)
    (hP : IsArithVar P (D + 1)) (hA : IsSmoothHerm A) :
    I P (D + 1) (fun _ => A.tensor (constLine c)) =
      I P (D + 1) (fun _ => A) - ((D + 1 : ℕ) : ℝ) * c * geomDeg P A D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«top_tensor_constLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_top_tensor_constLine_f505b69420e5
