-- Prove2me | Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
-- name    : Formalism.L2.Pj.dom_wtA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:24:32.450649+00:00
-- url     : https://prove2.me/theorems/76d67458-6d65-4fe2-a5e1-cd7f704b8372
-- title:
--   Pj: dom wt A
-- statement:
--   The Pj construction uses the dom wt A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L82-L91

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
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
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem Formalism.L2.Pj.dom_wtA {j : ℕ} (w : WeightFamilies.Wt D j) : Dom (wtA w) w.n := by sorry
