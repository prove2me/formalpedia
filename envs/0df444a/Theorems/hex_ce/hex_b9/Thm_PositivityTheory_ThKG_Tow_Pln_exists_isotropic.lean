-- Prove2me | Theorems.hex_ce.hex_b9.Thm_PositivityTheory_ThKG_Tow_Pln_exists_isotropic
-- name    : PositivityTheory.ThKG.Tow.Pln.exists_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:24.806478+00:00
-- url     : https://prove2.me/theorems/ceb967b7-f814-5e24-a041-2a2d2fd370aa
-- title:
--   Pln: exists isotropic
-- statement:
--   The Pln construction uses the exists isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneIso.lean#L58-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneIso.lean#L58-L119

import Definitions.hex_43.hex_78.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneCodiff
import Definitions.hex_72.hex_7d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneReal
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Tow.Pln.exists_isotropic (h : IsCMExt F E σ) (emb : ∀ w : InfinitePlace F, EmbOver E w) {n r s : ℕ} (hn : 3 ≤ n)
    (hr : 1 ≤ r) (hs : 1 ≤ s) {J : Matrix (Fin n) (Fin n) E} (hdet : J.det ≠ 0) {ε : E} (hε : ε = 1 ∨ ε = -1)
    (hJ : ∀ i j, σ (J j i) = ε * J i j) {κ : ℂ} (hκ0 : κ ≠ 0) (hκ : ∀ e : E →+* ℂ, star κ * e ε = κ)
    (hsig : ∀ w, HasSig (κ • J.map (emb w).1) r s) : ∃ x : Fin n → E, x ≠ 0 ∧ form σ J x x = 0 := by sorry
