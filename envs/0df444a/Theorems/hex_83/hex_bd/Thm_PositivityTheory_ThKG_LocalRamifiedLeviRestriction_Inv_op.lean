-- Prove2me | Theorems.hex_83.hex_bd.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_Inv_op
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.Inv.op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:35:48.601178+00:00
-- url     : https://prove2.me/theorems/83bda057-aad9-5940-8c9f-23f5c681922a
-- title:
--   Inv: op
-- statement:
--   The Inv construction uses the op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/KilEmpty.lean#L62-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/KilEmpty.lean#L62-L79

import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.Inv.op (hL : Inv e ν L) {l : kˣ} (hl : valuation k (l : k) = 1) {x c : Fin n → k} (hc : c ⬝ᵥ x = 1)
    {h : Matrix (Fin d) (Fin d) k} (hh : InP e h) (Φ) (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) :
    (fun S : Matrix (Fin n) (Fin d) k => Φ (idp (vecMulVec x c) ((l⁻¹ : kˣ) - 1) * S * h)) - (ν l : ℂ) • Φ ∈ LinearMap.ker L := by sorry
