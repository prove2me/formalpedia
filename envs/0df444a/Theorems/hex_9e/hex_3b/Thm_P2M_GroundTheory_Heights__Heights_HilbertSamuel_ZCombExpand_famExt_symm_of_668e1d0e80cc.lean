-- Prove2me | Theorems.hex_9e.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_famExt_symm_of_668e1d0e80cc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_famExt_symm_of_668e1d0e80cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:29.825199+00:00
-- url     : https://prove2.me/theorems/9e3b4bdf-2d4e-5974-adc7-d0fd64f01152
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Expand fam Ext symm of 668e1d0e80cc: P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Expand fam Ext symm of 668e1d0e80cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Expand fam Ext symm of 668e1d0e80cc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Expand fam Ext symm of 668e1d0e80cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombExpand.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombExpand.lean#L20-L31

import Mathlib
import Definitions.hex_53.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombExpand
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Definitions.hex_75.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombExpand
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_52.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_symm_a3acaa354a3c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis famExt_symm)
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZCombExpand
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {J : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_famExt_symm_of_668e1d0e80cc (e : Fin 2 → HermLine ι) (he : ∀ i, IsSmoothHerm (e i))
    (hJ : ∀ (L : Fin n → HermLine ι) (σ : Equiv.Perm (Fin n)), (∀ j, IsSmoothHerm (L j)) →
      J P n (L ∘ σ) = J P n L) :
    IsSymmForm (famExt J P n e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZCombExpand».«famExt_symm_of» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombExpand_famExt_symm_of_668e1d0e80cc
