-- Prove2me | Theorems.hex_9c.hex_84.Thm_GroundTheory_PAdicHodge_Laurent_prepInv_succ
-- name    : GroundTheory.PAdicHodge.Laurent.prepInv_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:20.298412+00:00
-- url     : https://prove2.me/theorems/9c84d92f-7452-5649-a083-ed412cebb9c6
-- title:
--   Laurent: prep Inv succ
-- statement:
--   The Laurent construction uses the prep Inv succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L166-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L166-L275

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}
variable (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H) (h₁ : ConvergesAt f τ₁)
  (h₂ : ConvergesAt f τ₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
  (hL : ‖f L‖ * τ₁ ^ L = F₁) (hL' : ∀ i, ‖f i‖ * τ₁ ^ i ≤ F₁)
  (hH : ‖f H‖ * τ₂ ^ H = F₂) (hH' : ∀ i, ‖f i‖ * τ₂ ^ i ≤ F₂)
  (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (he₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁)
  (he₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂)
include hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
set_option maxHeartbeats 1000000

theorem GroundTheory.PAdicHodge.Laurent.prepInv_succ {k : ℕ} (hk : PrepInv τ₁ τ₂ L H f F₁ F₂ lam k) :
    PrepInv τ₁ τ₂ L H f F₁ F₂ lam (k + 1) ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).1 - (prepSeq τ₁ τ₂ L H f k).1) τ₁ ≤
      lam ^ (k + 1) * F₁ ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).1 - (prepSeq τ₁ τ₂ L H f k).1) τ₂ ≤
      lam ^ (k + 1) * F₂ ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).2 - (prepSeq τ₁ τ₂ L H f k).2) τ₁ ≤ lam ^ (k + 1) ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).2 - (prepSeq τ₁ τ₂ L H f k).2) τ₂ ≤ lam ^ (k + 1) := by sorry
