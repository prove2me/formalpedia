-- Prove2me | Theorems.hex_da.hex_71.Thm_PositivityTheory_UnitaryDecomposition_Com_spread
-- name    : PositivityTheory.UnitaryDecomposition.Com.spread
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:05:02.713568+00:00
-- url     : https://prove2.me/theorems/da715ec0-78b3-50da-811e-e3a9e516c376
-- title:
--   Com: spread
-- statement:
--   The Com construction uses the spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/OneLeDiff.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/OneLeDiff.lean#L33-L52

import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter

theorem PositivityTheory.UnitaryDecomposition.Com.spread {n : ℕ} {lam : Fin (n + 1) → ℝ} (hl : Formalism.QuantumDeterminants.IsHCParam lam) {B : ℝ} (hB : ∀ a, |lam a| ≤ B) :
    (n : ℝ) ≤ 2 * B := by sorry
