-- Prove2me | Theorems.hex_97.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_KLI_dot_JJ
-- name    : PositivityTheory.SiegelWeilFormula.KLI.dot_JJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:22.930566+00:00
-- url     : https://prove2.me/theorems/97eb0573-fd5f-5115-a5b5-1942d674b73c
-- title:
--   KLI: dot JJ
-- statement:
--   The KLI construction uses the dot JJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L114-L117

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

theorem PositivityTheory.SiegelWeilFormula.KLI.dot_JJ (x y : Fin n → ℂ) :
    star (Sum.elim x y) ⬝ᵥ (JJ n *ᵥ Sum.elim x y) = star x ⬝ᵥ y - star y ⬝ᵥ x := by sorry
