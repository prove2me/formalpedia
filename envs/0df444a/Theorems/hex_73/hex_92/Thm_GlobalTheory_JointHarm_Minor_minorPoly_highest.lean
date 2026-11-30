-- Prove2me | Theorems.hex_73.hex_92.Thm_GlobalTheory_JointHarm_Minor_minorPoly_highest
-- name    : GlobalTheory.JointHarm.Minor.minorPoly_highest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:57.716127+00:00
-- url     : https://prove2.me/theorems/73924ebc-3fb1-5e9c-826a-07bf9b88cc4f
-- title:
--   Minor: minor Poly highest
-- statement:
--   The Minor construction uses the minor Poly highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L271-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L271-L312

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}

theorem GlobalTheory.JointHarm.Minor.minorPoly_highest : ∀ (σ : Type) [DecidableEq σ] (p r : ℕ) (z : Fin p × Fin r → σ),
    Function.Injective z → ∀ α : ℕ → ℕ, Antitone α → (∀ i, min p r ≤ i → α i = 0) →
    minorPoly z α ≠ 0 ∧ (∀ v ∈ (minorPoly z α).vars, v ∈ Set.range z) ∧
      BlockHW z α (minorPoly z α) := by sorry
