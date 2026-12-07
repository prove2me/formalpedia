-- Prove2me | Theorems.hex_9c.hex_c6.Thm_PositivityTheory_ThKG_Loc_Cone_om_pure
-- name    : PositivityTheory.ThKG.Loc.Cone.om_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:41:44.53848+00:00
-- url     : https://prove2.me/theorems/9cc67360-c995-59fa-97c5-25fca83dd23d
-- title:
--   Cone: om pure
-- statement:
--   The Cone construction uses the om pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ActsRhoFin.lean#L132-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ActsRhoFin.lean#L132-L187

import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKG.Loc.Cone.om_pure (hA : ActsEx) (hV : VacFixX) {B : Base F E} {M : Model σ X W} {χX χW om r s r' s'} (hP : IsPair B M χX χW om r s r' s')
    {K : Subgroup (UA σ X.J)} (hK : IsStab B K) (T : Finset (Pl F)) (u1 : UnrOff χX (T : Set (Pl F))) (u2 : UnrOff χW (T : Set (Pl F)))
    (f f₁ : SInf F _) (φ) (hSB : ∀ v, φ v ∈ SB _) (hT : ∀ v ∉ T, φ v = M.vac v) {k} (hk : k ∈ K)
    (h1 : Acts (evI F) (om (partU real_mul_self k, 1)) f f₁) :
    ∃ φ₁ : ∀ v : Pl F, Fl F v n d, (∀ v, φ₁ v ∈ SB _ ∧ Acts (evFin F v) (om (partU (idem_mul_self v) k, 1)) (φ v) (φ₁ v)) ∧
      (∀ v ∉ T, φ₁ v = M.vac v) ∧ om (k, 1) (pure f φ) = pure f₁ φ₁ := by sorry
