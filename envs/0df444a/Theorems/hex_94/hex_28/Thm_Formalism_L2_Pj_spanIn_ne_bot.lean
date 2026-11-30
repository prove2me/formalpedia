-- Prove2me | Theorems.hex_94.hex_28.Thm_Formalism_L2_Pj_spanIn_ne_bot
-- name    : Formalism.L2.Pj.spanIn_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:18.468855+00:00
-- url     : https://prove2.me/theorems/9428f6b2-e873-50e8-9287-a72204eb1dbb
-- title:
--   Pj: span In ne bot
-- statement:
--   The Pj construction uses the span In ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L12-L22

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}

theorem Formalism.L2.Pj.spanIn_ne_bot {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
    (j : ℕ) (w : WeightFamilies.Wt D j) {s : Set (R j)} {f : R j} (hf : f ∈ s) (hc : f ∈ cutR C j w) (h0 : f ≠ 0) :
    spanIn C j w s ≠ ⊥ := by sorry
