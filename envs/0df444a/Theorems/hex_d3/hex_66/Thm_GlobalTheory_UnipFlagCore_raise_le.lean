-- Prove2me | Theorems.hex_d3.hex_66.Thm_GlobalTheory_UnipFlagCore_raise_le
-- name    : GlobalTheory.UnipFlagCore.raise_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:06.662136+00:00
-- url     : https://prove2.me/theorems/d366134a-f2a2-565d-ae83-209fcf27eda9
-- title:
--   Unip Flag Core: raise le
-- statement:
--   The Unip Flag Core construction uses the raise le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L200-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L200-L200

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
omit [Fintype ι]

theorem GlobalTheory.UnipFlagCore.raise_le (i : ℕ) : raise ε w (i + 1) ≤ raise ε w i := by sorry
