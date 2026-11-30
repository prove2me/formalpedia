-- Prove2me | Theorems.hex_4c.hex_66.Thm_PI_SchurPlaces_LeviLA_levi_place
-- name    : PI.SchurPlaces.LeviLA.levi_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:49.650156+00:00
-- url     : https://prove2.me/theorems/4c663832-f5c3-501a-abb2-7f02520fca38
-- title:
--   Levi LA: levi place
-- statement:
--   The Levi LA construction uses the levi place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L402-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L402-L511

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}

theorem PI.SchurPlaces.LeviLA.levi_place (H : Frame ε e f z w) (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ V : (Matrix (Fin n) (Fin n) ℂ)ˣ, (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * V = Formalism.REAL.Jm ε ∧
      (∀ a, (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ e a = e a) ∧ (∀ a, (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ f a = f a) ∧
      (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ z = z ∧
      (∀ a b, hJ ε (w a) ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b) =
        hJ ε (w a) ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b)) ∧
      InN ε e z (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * U) := by sorry
