-- Prove2me | Theorems.hex_b6.hex_01.Thm_Formalism_L2_KerInert_SecondKernelProjection_embN_eq_nrmR
-- name    : Formalism.L2.KerInert.SecondKernelProjection.embN_eq_nrmR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:03:42.830773+00:00
-- url     : https://prove2.me/theorems/b6019a8a-60e5-5e1f-a323-4969f3d5abbb
-- title:
--   Second Kernel Projection: emb N eq nrm R
-- statement:
--   The Second Kernel Projection construction uses the emb N eq nrm R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L73-L73

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open Formalism.BasicNotions Formalism.MainNotions.G.CmpJ Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m}
  {G : GAtP p}

theorem Formalism.L2.KerInert.SecondKernelProjection.embN_eq_nrmR (S : StepIn M i hi G) (β : S.Ch) (x : (M.lat i).V) : S.embN β x = nrmR S β (M.emb i x) := by sorry
