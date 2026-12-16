-- Prove2me | Theorems.hex_b6.hex_74.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_M_le
-- name    : Formalism.MainNotions.G.CmpJ.PCard.finrank_M_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:14:38.116922+00:00
-- url     : https://prove2.me/theorems/b674d5fd-5404-559b-8c97-29e049ddabca
-- title:
--   PCard: finrank M le
-- statement:
--   The PCard construction uses the finrank M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L163-L166

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}

theorem Formalism.MainNotions.G.CmpJ.PCard.finrank_M_le [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] (S : StepIn M i hi G) (hR : ChartRankGe S) :
    finrank G.O G.M ≤ Fintype.card (M.lat i).ι := by sorry
