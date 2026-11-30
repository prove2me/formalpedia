-- Prove2me | Theorems.hex_5a.hex_ac.Thm_PositivityTheory_SiegelWeilFormula_AStep_polyFac
-- name    : PositivityTheory.SiegelWeilFormula.AStep.polyFac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:05.862814+00:00
-- url     : https://prove2.me/theorems/5aac7773-b734-5de8-8023-f29f3826c4a3
-- title:
--   AStep: poly Fac
-- statement:
--   The AStep construction uses the poly Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L36-L41

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep

theorem PositivityTheory.SiegelWeilFormula.AStep.polyFac (p : Polynomial ℂ) (s₀ : ℂ) :
    ∃ q : Polynomial ℂ, (∀ z, p.eval z = (z - s₀) ^ p.rootMultiplicity s₀ * q.eval z) ∧ (p ≠ 0 → q.eval s₀ ≠ 0) := by sorry
