-- Prove2me | Theorems.hex_69.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_pair_one_284d1b21e8f7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_pair_one_284d1b21e8f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:06:07.017912+00:00
-- url     : https://prove2.me/theorems/6928dbed-e706-4ebd-b662-ac65f48210d6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle pair one 284d1b21e8f7: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle pair one 284d1b21e8f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle pair one 284d1b21e8f7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle pair one 284d1b21e8f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L62-L63

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_pair_one_284d1b21e8f7 (x x' : Ix κ → Ω) (k : Ix κ) : pair x x' ⟨1, k.2⟩ = x' k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCoeffCycle».«pair_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_pair_one_284d1b21e8f7
