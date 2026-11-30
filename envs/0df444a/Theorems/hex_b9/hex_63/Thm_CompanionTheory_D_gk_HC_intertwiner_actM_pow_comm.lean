-- Prove2me | Theorems.hex_b9.hex_63.Thm_CompanionTheory_D_gk_HC_intertwiner_actM_pow_comm
-- name    : CompanionTheory.D.gk.HC.intertwiner_actM_pow_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:41:48.865578+00:00
-- url     : https://prove2.me/theorems/b963a32a-ede7-5d96-a0ba-1614f65b58b4
-- title:
--   HC: intertwiner act M pow comm
-- statement:
--   The HC construction uses the intertwiner act M pow comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SecondDerivativeHolds.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SecondDerivativeHolds.lean#L68-L96

import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
import Theorems.hex_f8.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_actM_pow_mem_of_isKStableSub_inK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.intertwiner_actM_pow_comm {W W' : Submodule ℂ (smD ε σ)} (hW : IsKStableSub ε (smE ε σ) W)
    (hW' : IsKStableSub ε (smE ε σ) W') (φ : W →ₗ[ℂ] W')
    (hφ : ∀ a b, ε a = ε b → ∀ x : W, φ (resB W hW a b x) = resB W' hW' a b (φ x))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z) (m : ℕ) (x : W) :
    ((φ ⟨((actM (smE ε σ) Z) ^ m) x, actM_pow_mem_of_isKStableSub_inK hW hZ x.2 m⟩ : W') : smD ε σ) =
      ((actM (smE ε σ) Z) ^ m) (φ x) := by sorry
