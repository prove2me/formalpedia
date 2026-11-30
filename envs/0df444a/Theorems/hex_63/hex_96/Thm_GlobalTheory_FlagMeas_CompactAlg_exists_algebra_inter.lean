-- Prove2me | Theorems.hex_63.hex_96.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_algebra_inter
-- name    : GlobalTheory.FlagMeas.CompactAlg.exists_algebra_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:52.638581+00:00
-- url     : https://prove2.me/theorems/6396b409-a949-5a2d-99ee-50a5d61ca90f
-- title:
--   Compact Alg: exists algebra inter
-- statement:
--   The Compact Alg construction uses the exists algebra inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L364-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L364-L417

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

theorem GlobalTheory.FlagMeas.CompactAlg.exists_algebra_inter (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) (hW : IsIsoFlag ε j W) (p q : ℕ)
    (hp : (univ.filter fun a => ε a = true).card = p) (hq : (univ.filter fun a => ε a = false).card = q) :
    ∃ (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
      (E : Fin ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) → Matrix (Fin n) (Fin n) ℂ),
      (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) ∧ (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧
      (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) ∧
      maxK ε ∩ flagM ε W = {g | uMat g - 1 ∈ A} := by sorry
