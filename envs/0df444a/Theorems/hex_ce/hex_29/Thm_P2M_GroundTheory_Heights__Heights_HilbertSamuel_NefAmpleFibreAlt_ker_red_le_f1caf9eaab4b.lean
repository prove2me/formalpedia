-- Prove2me | Theorems.hex_ce.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ker_red_le_f1caf9eaab4b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ker_red_le_f1caf9eaab4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:34.662508+00:00
-- url     : https://prove2.me/theorems/ce29fcf6-70ea-5da4-b6e9-aee2ae97b4c9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ker red le f1caf9eaab4b: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ker red le f1caf9eaab4b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ker red le f1caf9eaab4b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt ker red le f1caf9eaab4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L27-L31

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ker_red_le_f1caf9eaab4b {J : Ideal (MRing ι)} (hp : ((p : ℕ) : MRing ι) ∈ J) :
    RingHom.ker (red (ι := ι) p) ≤ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleFibreAlt».«ker_red_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ker_red_le_f1caf9eaab4b
