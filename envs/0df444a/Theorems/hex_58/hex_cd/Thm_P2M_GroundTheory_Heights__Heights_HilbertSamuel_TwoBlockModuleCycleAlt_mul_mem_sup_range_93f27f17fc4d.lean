-- Prove2me | Theorems.hex_58.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mul_mem_sup_range_93f27f17fc4d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mul_mem_sup_range_93f27f17fc4d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:25.702456+00:00
-- url     : https://prove2.me/theorems/58cd74f7-36ce-5127-9461-83673679ac43
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mul mem sup range 93f27f17fc4d: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mul mem sup
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mul mem sup range 93f27f17fc4d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt mul mem sup range 93f27f17fc4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L38-L46

import Mathlib
import Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Definitions.hex_3a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
variable {K : Type} {ι : K → Type} {τ : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mul_mem_sup_range_93f27f17fc4d {R : Type*} [CommRing R] {P : Ideal R} {s : R} {v : τ → R} (i : τ) {y : R}
    (hy : y ∈ P ⊔ Ideal.span {s}) : v i * y ∈ P ⊔ Ideal.span (Set.range fun j => s * v j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleCycleAlt».«mul_mem_sup_range» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mul_mem_sup_range_93f27f17fc4d
