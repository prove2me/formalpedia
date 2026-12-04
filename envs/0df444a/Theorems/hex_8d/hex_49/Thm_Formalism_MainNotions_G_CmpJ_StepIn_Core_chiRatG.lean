-- Prove2me | Theorems.hex_8d.hex_49.Thm_Formalism_MainNotions_G_CmpJ_StepIn_Core_chiRatG
-- name    : Formalism.MainNotions.G.CmpJ.StepIn.Core.chiRatG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:13.942738+00:00
-- url     : https://prove2.me/theorems/8d4992e1-b9bb-5bb2-92d5-867e5f01c99a
-- title:
--   Core: chi Rat G
-- statement:
--   The Core construction uses the chi Rat G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpJMemSpan.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpJMemSpan.lean#L48-L52

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
open Formalism.MainNotions.G.CmpJ.StepIn

theorem Formalism.MainNotions.G.CmpJ.StepIn.Core.chiRatG {e : D.what₂.LL →+* G.Kf} {β : S.Ch} (H : S.Core e β) (a : S.cmpt β) (γ : ((S.charts.gat β).lev a).Γ) :
    ∃ r : D.what₂.LL, e r = algebraMap G.O G.Kf (((S.charts.gat β).lev a).χ γ : G.O) := by sorry
