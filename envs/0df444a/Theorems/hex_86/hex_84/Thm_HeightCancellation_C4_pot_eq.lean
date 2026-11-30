-- Prove2me | Theorems.hex_86.hex_84.Thm_HeightCancellation_C4_pot_eq
-- name    : HeightCancellation.C4.pot_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:42.072405+00:00
-- url     : https://prove2.me/theorems/8684df1a-4db7-5916-91f3-d8d8549a06e6
-- title:
--   C4: pot eq
-- statement:
--   The C4 construction uses the pot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L146-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L146-L167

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
variable {p q : ℕ}
open Classical

theorem HeightCancellation.C4.pot_eq {Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hΓ : Γ.PosDef) (i : Fin (p + q)) :
    pot Γ (i + 1) = (1 / 2) * Real.log (detFac p i Γ).re + if IsProperStep (p + q) p i then
      (1 / 2) * Real.log (minorIJ Γ (stepCols (p + q) p i) (stepCols (p + q) p i)).re else 0 := by sorry
