-- Prove2me | Theorems.hex_78.hex_d0.Thm_HeightCancellation_C4_log_grN
-- name    : HeightCancellation.C4.log_grN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:59:07.210488+00:00
-- url     : https://prove2.me/theorems/78d041ca-1047-4f61-b0a8-7e4a73de2c01
-- title:
--   C4: log gr N
-- statement:
--   The C4 construction uses the log gr N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L57-L65

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder

theorem HeightCancellation.C4.log_grN {r : ℕ} {Γ : Matrix (Fin r) (Fin r) ℂ} (hΓ : Γ.PosDef) {k : ℕ} (hk : k < r) :
    0 < grN Γ k ∧ Real.log (grN Γ k) =
      (1 / 2) * Real.log (leadMinor Γ (k + 1)) - (1 / 2) * Real.log (leadMinor Γ k) := by sorry
