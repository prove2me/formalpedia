-- Prove2me | Theorems.hex_8e.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:10.634755+00:00
-- url     : https://prove2.me/theorems/8e4e47a5-6069-5d13-90f4-f4c591cc3d98
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt red surjective 6a59d6b0919c: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt red surjective 6a59d6b0919c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt red surjective 6a59d6b0919c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt red surjective 6a59d6b0919c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L24-L25

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
variable {K : Type} {ι : K → Type} (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c : Function.Surjective (red (ι := ι) p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleFibreAlt».«red_surjective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
