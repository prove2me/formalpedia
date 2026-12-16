-- Prove2me | Theorems.hex_56.hex_46.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftInv_cmpLiftOf_of_evValC
-- name    : Formalism.MainNotions.G.CmpJ.PCmpLiftInv.cmpLiftOf_of_evValC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:53:45.47795+00:00
-- url     : https://prove2.me/theorems/56468e39-77cf-5699-84b5-0e7d802e8e8d
-- title:
--   PCmp Lift Inv: cmp Lift Of of ev Val C
-- statement:
--   The PCmp Lift Inv construction uses the cmp Lift Of of ev Val C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypLiftInv.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypLiftInv.lean#L106-L108

import Definitions.hex_8a.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftTw
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_31.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLiftInv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl Formalism.MainNotions.G.CmpJ.PCmpLift
  Formalism.MainNotions.G.CmpJ.PCmpLiftDesc Formalism.MainNotions.G.CmpJ.PCmpLiftTw
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}

theorem Formalism.MainNotions.G.CmpJ.PCmpLiftInv.cmpLiftOf_of_evValC (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (h : ∀ β, EvValCAt S β) : CmpLiftOf S e := by sorry
