-- Prove2me | Theorems.hex_71.hex_d7.Thm_PositivityTheory_ThKCT_Fr_exists_levi
-- name    : PositivityTheory.ThKCT.Fr.exists_levi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:31.290307+00:00
-- url     : https://prove2.me/theorems/71d76693-9b1f-5bda-a197-00f7d9cf2f59
-- title:
--   Fr: exists levi
-- statement:
--   The Fr construction uses the exists levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/MatCancel.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/MatCancel.lean#L137-L142

import Definitions.hex_e2.hex_a1.Def_Development_WeilBound_ThetaLifts_SmallCones_ColsOfMul
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_93.hex_96.Thm_PositivityTheory_ThKG_Tow_Levi_exists_levi
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi (sig_sig cA_cA exists_UA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
variable {ε : E} {A' : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) E}

theorem PositivityTheory.ThKCT.Fr.exists_levi (hσ : IsCMExt F E σ) (h : IsFr (σ : E →+* E) ε Y.J Y₁.J H.ι H.x H.y A') (t : (AE F E)ˣ) (g : UA σ Y₁.J) :
    ∃ m : UA σ Y.J, IsLevi H t g m ∧
      mat m = fr (incM F H.ι) (incV F H.x) (incV F H.y) * dg (mat g) t.1 (cA σ (t⁻¹).1) * incM F A' := by sorry
