-- Prove2me | Theorems.hex_4f.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_mConeMap_lin_2b345d5a5940
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_mConeMap_lin_2b345d5a5940
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:25.613054+00:00
-- url     : https://prove2.me/theorems/4f9dd204-5ac8-5187-97ce-309842f253ef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle m Cone Map lin 2b345d5a5940: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle m Cone Map lin 2b345d5a59
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle m Cone Map lin 2b345d5a5940 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle m Cone Map lin 2b345d5a5940 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L50-L56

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_mConeMap_lin_2b345d5a5940 (x x' : Ix κ → Ω) (b : Fin 2) (a : Ix κ → ℤ) :
    mConeMap (pair x x') (∑ k : Ix κ, C (a k) * X (⟨b, k.2⟩ : Σ k, FinTwoTypeFamily κ k)) =
      C (∑ k, (a k : Ω) * pair x x' ⟨b, k.2⟩) * X b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCoeffCycle».«mConeMap_lin» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_mConeMap_lin_2b345d5a5940
