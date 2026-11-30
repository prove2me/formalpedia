-- Prove2me | Theorems.hex_52.hex_05.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_flag_algebra
-- name    : GlobalTheory.FlagMeas.CompactAlg.exists_flag_algebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:06.93779+00:00
-- url     : https://prove2.me/theorems/520594f8-74cd-598e-a2a3-16aa6beb6412
-- title:
--   Compact Alg: exists flag algebra
-- statement:
--   The Compact Alg construction uses the exists flag algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L226-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L226-L362

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.exists_flag_algebra (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) (hW : IsIsoFlag ε j W) (p q : ℕ)
    (hp : (univ.filter fun a => ε a = true).card = p) (hq : (univ.filter fun a => ε a = false).card = q) :
    ∃ B : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ X, X ∈ B ↔ Formalism.REAL.Jm ε * X = X * Formalism.REAL.Jm ε ∧ ∀ i, ∀ y ∈ W i, X *ᵥ y ∈ W i ∧ Xᴴ *ᵥ y ∈ W i) ∧
      Module.finrank ℂ B = (p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2 := by sorry
