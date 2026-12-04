-- Prove2me | Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_G_CmpJ_StepIn_valIntJ_of
-- name    : Formalism.MainNotions.G.CmpJ.StepIn.valIntJ_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:18:23.128093+00:00
-- url     : https://prove2.me/theorems/798e1ec7-bee3-5f31-a55d-3bc08dd897df
-- title:
--   Step In: val Int J of
-- statement:
--   The Step In construction uses the val Int J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/IntAtJIffN.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/IntAtJIffN.lean#L94-L95

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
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
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
open Formalism.MainNotions.G.CmpJ.StepIn
variable {S}
variable (S)
variable {S}

theorem Formalism.MainNotions.G.CmpJ.StepIn.valIntJ_of (e : D.what₂.LL →+* G.Kf) (w : D.what₂.places.Pl) (hU : ∀ β, S.TwUnit w β) (h : S.ValIntN e w) : S.ValIntJ e w := by sorry
