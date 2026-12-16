-- Prove2me | Theorems.hex_56.hex_25.Thm_Formalism_MainNotions_G_CmpJ_PCard_fin_fac
-- name    : Formalism.MainNotions.G.CmpJ.PCard.fin_fac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:14:19.173599+00:00
-- url     : https://prove2.me/theorems/56252517-59fb-50e9-b3a9-6c71e2dcf65e
-- title:
--   PCard: fin fac
-- statement:
--   The PCard construction uses the fin fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L9-L11

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module

theorem Formalism.MainNotions.G.CmpJ.PCard.fin_fac {R ι : Type} [CommRing R] [DecidableEq ι] {φ : ι → Type} [∀ b, AddCommGroup (φ b)] [∀ b, Module R (φ b)]
    [Module.Finite R (∀ b, φ b)] (b : ι) : Module.Finite R (φ b) := by sorry
