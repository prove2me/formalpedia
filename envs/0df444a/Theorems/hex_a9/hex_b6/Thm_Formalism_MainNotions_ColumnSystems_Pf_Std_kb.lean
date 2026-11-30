-- Prove2me | Theorems.hex_a9.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kb
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.kb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:18:09.800617+00:00
-- url     : https://prove2.me/theorems/a9b60ad9-b2e6-42a3-9276-ba0de540c3d3
-- title:
--   Std: kb
-- statement:
--   The Std construction uses the kb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdLowerBounds.lean#L349-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdLowerBounds.lean#L349-L357

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.kb (S : Std C0 Cde CE1 CE2 H X) : X.k * X.b' ≤ X.a := by sorry
