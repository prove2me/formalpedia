-- Prove2me | Theorems.hex_63.hex_ed.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_onC_eGood
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.onC_eGood
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:20.778008+00:00
-- url     : https://prove2.me/theorems/63eda7f1-0cd0-5091-84a5-fc8a8ffbd3a6
-- title:
--   Place Label Teichmuller: on C e Good
-- statement:
--   The Place Label Teichmuller construction uses the on C e Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L293-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L293-L378

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
  {P : ι → Type} [∀ i, Fintype (P i)]
variable (E : ∀ i, P i → MonoidAlgebra ℂ (G i)) (good : (∀ i, P i) → Prop)
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.onC_eGood (hid : ∀ i p, E i p * E i p = E i p) (hcen : ∀ i p a, E i p * a = a * E i p)
    (hsum : ∀ i, ∑ p, E i p = 1)
    (Φ : Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ i, G i)) →ₐ[ℂ] Module.End ℂ W) (F : W) (lab : ∀ i, P i)
    (h : ∀ i p, p ≠ lab i → onC Φ (plc i (E i p)) F = 0) :
    (good lab → onC Φ (eGood E good) F = F) ∧ (¬ good lab → onC Φ (eGood E good) F = 0) := by sorry
