-- Prove2me | Theorems.hex_95.hex_f9.Thm_PositivityTheory_SiegelWeilFormula_KLI_big_eq
-- name    : PositivityTheory.SiegelWeilFormula.KLI.big_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:50.844278+00:00
-- url     : https://prove2.me/theorems/95f9b86a-aabd-5c6e-a987-e777548d9682
-- title:
--   KLI: big eq
-- statement:
--   The KLI construction uses the big eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L224-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L224-L267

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

theorem PositivityTheory.SiegelWeilFormula.KLI.big_eq (g : GR n) (h : IsUnit (mR g).toBlocks₂₁.det) :
    ∃ a b b' : Matrix (Fin n) (Fin n) ℂ, IsUnit a.det ∧ bᴴ = b ∧ b'ᴴ = b' ∧ g = mG a * nG b * jG n * nG b' := by sorry
