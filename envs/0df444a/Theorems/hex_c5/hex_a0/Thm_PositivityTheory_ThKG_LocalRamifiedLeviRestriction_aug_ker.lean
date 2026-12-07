-- Prove2me | Theorems.hex_c5.hex_a0.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_aug_ker
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.aug_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:41.256956+00:00
-- url     : https://prove2.me/theorems/c5a0f9c6-dfff-5714-82a0-261a09ed4fb7
-- title:
--   Local Ramified Levi Restriction: aug ker
-- statement:
--   The Local Ramified Levi Restriction construction uses the aug ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/LocalMultiplicityOneIrreducibleGL.lean#L184-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/LocalMultiplicityOneIrreducibleGL.lean#L184-L213

import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_LocalMultiplicityOneIrreducibleGL
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.aug_ker (hL : Inv e ν L) {l : kˣ} (hl : valuation k (l : k) = 1) (hν : ν l ≠ 1) :
    augF n d₁ ν 1 ≤ LinearMap.ker (L ∘ₗ tn₁ e (one n) (one n)) := by sorry
