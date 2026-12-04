-- Prove2me | Theorems.hex_8d.hex_ae.Thm_Formalism_MainNotions_Inhab_TieHyp_fillsAll
-- name    : Formalism.MainNotions.Inhab.TieHyp.fillsAll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:52.056783+00:00
-- url     : https://prove2.me/theorems/8dae33e4-d821-53a4-a811-2d511ca66d8d
-- title:
--   Tie Hyp: fills All
-- statement:
--   The Tie Hyp construction uses the fills All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmExtra.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmExtra.lean#L28-L30

import Definitions.hex_83.hex_53.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmPoint
import Definitions.hex_77.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_GaugeExists
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField

theorem Formalism.MainNotions.Inhab.TieHyp.fillsAll {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ}
    (H : TieHyp gatT L0 kapI ep) (K : G.Consts) (Cr : ℝ) (Λ : LatIn D) : FillsAll gatT (H.Gy K Cr Λ) := by sorry
