-- Prove2me | Theorems.hex_d1.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gridSum_chain_35888165dc6e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gridSum_chain_35888165dc6e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:06.54399+00:00
-- url     : https://prove2.me/theorems/d1d3b658-e9c3-573d-ae27-b66679b71d95
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum grid Sum chain 35888165dc6e: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum grid Sum chain 35888165dc6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum grid Sum chain 35888165dc6e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum grid Sum chain 35888165dc6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockChainSum.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockChainSum.lean#L15-L26

import Mathlib
import Definitions.hex_6e.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockChainSum
import Definitions.hex_6a.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepLocal
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_b3.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGridSum
import Definitions.hex_02.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IdxAssembleStA
import Definitions.hex_eb.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockChainSum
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.IdxAsm Filter Asymptotics
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gridSum_chain_35888165dc6e (D i : ℕ) (hi : i ≤ D) :
    (fun n : ℕ => (∑ j ∈ Finset.range n,
        ((n - j - 1 : ℕ) : ℝ) ^ i * (j : ℝ) ^ (D - i) / ((i.factorial : ℝ) * ((D - i).factorial : ℝ))) -
      (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockChainSum».«gridSum_chain» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gridSum_chain_35888165dc6e
