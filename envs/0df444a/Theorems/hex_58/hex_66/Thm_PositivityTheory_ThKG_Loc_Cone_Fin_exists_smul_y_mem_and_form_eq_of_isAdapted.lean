-- Prove2me | Theorems.hex_58.hex_66.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_exists_smul_y_mem_and_form_eq_of_isAdapted
-- name    : PositivityTheory.ThKG.Loc.Cone.Fin.exists_smul_y_mem_and_form_eq_of_isAdapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:35.326636+00:00
-- url     : https://prove2.me/theorems/586652a0-9379-5edb-88bd-b5a880676910
-- title:
--   Fin: exists smul y mem and form eq of is Adapted
-- statement:
--   The Fin construction uses the exists smul y mem and form eq of is Adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/Plane.lean#L88-L91

import Definitions.hex_55.hex_7f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureCancel
import Definitions.hex_0e.hex_55.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_Plane
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
variable {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKG.Loc.Cone.Fin.exists_smul_y_mem_and_form_eq_of_isAdapted {B : Base F E} {m : ℕ} {Y₁ : Spc F E m} {H : Plane E n m} {i j : ℕ} (h : H.IsAdapted σ B X Y₁ i j) :
    ∀ z ∈ X.L, ∃ s : E, s • H.y ∈ X.L ∧ form σ X.J z H.x = s * form σ X.J H.y H.x := by sorry
