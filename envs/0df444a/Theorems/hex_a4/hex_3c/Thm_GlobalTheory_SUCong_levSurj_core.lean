-- Prove2me | Theorems.hex_a4.hex_3c.Thm_GlobalTheory_SUCong_levSurj_core
-- name    : GlobalTheory.SUCong.levSurj_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:44.939017+00:00
-- url     : https://prove2.me/theorems/a43cb78f-ee58-513d-9529-6da08bb57d45
-- title:
--   SUCong: lev Surj core
-- statement:
--   The SUCong construction uses the lev Surj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L69-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L69-L102

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levSurj_core {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (τ : R →+* R) (H H' X₀ N : Matrix n n R) (p w v t : R) (k : ℕ)
    (hτ : ∀ a, τ (τ a) = a) (hp : τ p = p) (hw : w + τ w = 1) (hv : (w - τ w) * v = 1)
    (hloc : ∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) (hnt : ¬ ∃ s, p * s = 1)
    (hH : Formalism.UG.cT τ H = H) (hHH : H * H' = 1) (hX₀ : Formalism.UG.cT τ X₀ * H + H * X₀ = p • N)
    (htr : X₀.trace = p * t) (hk : 1 ≤ k) :
    ∃ g X' D : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g.det = 1 ∧ g = 1 + p ^ k • X' ∧
      X' = X₀ + p • D := by sorry
