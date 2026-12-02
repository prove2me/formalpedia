-- Prove2me | Theorems.hex_5a.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_congr_59e7eb5ac7a6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_congr_59e7eb5ac7a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:27.995062+00:00
-- url     : https://prove2.me/theorems/5a0fcdbe-6c64-5281-88f5-80da21bae40c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle congr 59e7eb5ac7a6: P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle congr 59e7eb5ac7a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle congr 59e7eb5ac7a6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle congr 59e7eb5ac7a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L137-L146

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_congr_59e7eb5ac7a6 {P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)} {f f' : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι}
    (h : P ⊔ Ideal.span {f} = P ⊔ Ideal.span {f'}) :
    NumbersDVR.divCycle P f = NumbersDVR.divCycle P f' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SemiampleNefAlt».«divCycle_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_congr_59e7eb5ac7a6
