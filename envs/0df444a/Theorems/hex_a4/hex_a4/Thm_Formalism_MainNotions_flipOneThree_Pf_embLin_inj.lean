-- Prove2me | Theorems.hex_a4.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_embLin_inj
-- name    : Formalism.MainNotions.flipOneThree.Pf.embLin_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:12.898489+00:00
-- url     : https://prove2.me/theorems/a4a440c8-0135-5a50-a12d-efc008b6a46f
-- title:
--   Pf: emb Lin inj
-- statement:
--   The Pf construction uses the emb Lin inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L84-L87

import Definitions.hex_4d.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundOfEdgeCount
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.embLin_inj : Function.Injective (embLin R k) := by sorry
