-- Prove2me | Theorems.hex_d8.hex_93.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_second_mul_parabolic
-- name    : PositivityTheory.SiegelWeilFormula.KLI.automorphy_second_mul_parabolic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:42.620487+00:00
-- url     : https://prove2.me/theorems/d893ef36-ce52-5cb8-864c-349fbef91f16
-- title:
--   KLI: automorphy second mul parabolic
-- statement:
--   The KLI construction uses the automorphy second mul parabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L158-L159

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

theorem PositivityTheory.SiegelWeilFormula.KLI.automorphy_second_mul_parabolic (M N : M2 n) (h : M.toBlocks₂₁ = 0) : u2 (M * N) = M.toBlocks₂₂ * u2 N := by sorry
