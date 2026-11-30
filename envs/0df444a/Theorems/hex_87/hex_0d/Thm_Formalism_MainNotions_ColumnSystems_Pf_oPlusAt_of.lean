-- Prove2me | Theorems.hex_87.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_oPlusAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.oPlusAt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:05.589384+00:00
-- url     : https://prove2.me/theorems/870d58ec-ab39-563e-b357-193a4eca3e6e
-- title:
--   Pf: o Plus At of
-- statement:
--   The Pf construction uses the o Plus At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OPlusAtOf.lean#L9-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OPlusAtOf.lean#L9-L107

import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_15.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OPlusAtOf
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

theorem Formalism.MainNotions.ColumnSystems.Pf.oPlusAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    OPlusAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
