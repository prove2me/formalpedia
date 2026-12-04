-- Prove2me | Theorems.hex_a3.hex_b9.Thm_PositivityTheory_SiegelWeilFormula_KLI_inG_dot
-- name    : PositivityTheory.SiegelWeilFormula.KLI.inG_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:28.523588+00:00
-- url     : https://prove2.me/theorems/a3b900d3-8496-51d1-af3e-e6aeb36fc643
-- title:
--   KLI: in G dot
-- statement:
--   The KLI construction uses the in G dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L119-L122

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KLI.inG_dot {M : M2 n} (h : InG M) (z : Fin n ⊕ Fin n → ℂ) :
    star (M *ᵥ z) ⬝ᵥ (JJ n *ᵥ (M *ᵥ z)) = star z ⬝ᵥ (JJ n *ᵥ z) := by sorry
