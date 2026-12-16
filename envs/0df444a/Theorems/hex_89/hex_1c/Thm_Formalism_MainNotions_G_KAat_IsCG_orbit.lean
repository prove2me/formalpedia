-- Prove2me | Theorems.hex_89.hex_1c.Thm_Formalism_MainNotions_G_KAat_IsCG_orbit
-- name    : Formalism.MainNotions.G.KAat.IsCG.orbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:44:25.564498+00:00
-- url     : https://prove2.me/theorems/891cc83c-288c-59d1-a36d-fdb4b4b4f5f0
-- title:
--   Is CG: orbit
-- statement:
--   The Is CG construction uses the orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ExistsIsCGBases.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ExistsIsCGBases.lean#L83-L91

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
variable {S} {e : D.what₂.LL →+* G.Kf}

theorem Formalism.MainNotions.G.KAat.IsCG.orbit (H : ∀ β, S.Core e β) (X : ChX S) {a a' : G.comp} {L L' : G.P.Tup} {c : C.cls i}
    {γ₀ γ₁ : GL (Fin (D.R.N i)) D.host.E} (h : IsCG S a L c γ₀) (h' : IsCG S a' L' c γ₁) :
    a = a' ∧ ∃ γ : (G.lev a).Γ, L' = (G.lev a).smul γ L := by sorry
