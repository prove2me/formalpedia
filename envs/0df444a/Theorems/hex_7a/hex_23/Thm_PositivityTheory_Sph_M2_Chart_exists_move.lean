-- Prove2me | Theorems.hex_7a.hex_23.Thm_PositivityTheory_Sph_M2_Chart_exists_move
-- name    : PositivityTheory.Sph.M2.Chart.exists_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:27.696611+00:00
-- url     : https://prove2.me/theorems/7a23f0d6-cda1-52b6-a77e-6fea951a3506
-- title:
--   Chart: exists move
-- statement:
--   The Chart construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L81-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L81-L105

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.Chart.exists_move {ϖ : L} {q : ℕ} (hU : IsUnramInv ϖ c q) {Y : Matrix (Fin m ⊕ Fin m) (Fin m) L}
    (hf : ∀ z, Y *ᵥ z = 0 → z = 0) (hY : Yᵀ * Wm L (Fin m) * Y.map c = 0) :
    ∃ k k' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) L, k * k' = 1 ∧ Iso c (Wm L (Fin m)) (Wm L (Fin m)) k ∧
      (∀ i j, Valued.v (k i j) ≤ 1) ∧ (∀ i j, Valued.v (k' i j) ≤ 1) ∧
      ∃ T : Matrix (Fin m) (Fin m) L, IsUnit T.det ∧ k * Y = fromRows T (0 : Matrix (Fin m) (Fin m) L) := by sorry
