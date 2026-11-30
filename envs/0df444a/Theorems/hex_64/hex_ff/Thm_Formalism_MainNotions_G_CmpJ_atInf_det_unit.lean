-- Prove2me | Theorems.hex_64.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_atInf_det_unit
-- name    : Formalism.MainNotions.G.CmpJ.atInf_det_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:13:46.256985+00:00
-- url     : https://prove2.me/theorems/64ff35f4-1611-56f3-a9d7-58ec6dbaa09f
-- title:
--   Cmp J: at Inf det unit
-- statement:
--   The Cmp J construction uses the at Inf det unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L217-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L217-L222

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)

theorem Formalism.MainNotions.G.CmpJ.atInf_det_unit {E : Type} [Field E] {Tau : Type} {n : ℕ} (emb : Tau → E →+* ℂ) (B : GL (Fin n) E) (τ : Tau) :
    IsUnit (atInf emb (B : Matrix (Fin n) (Fin n) E) τ).det := by sorry
