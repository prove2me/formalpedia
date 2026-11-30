-- Prove2me | Theorems.hex_b0.hex_27.Thm_GlobalTheory_JointHarm_Minor_telescope
-- name    : GlobalTheory.JointHarm.Minor.telescope
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:54.130451+00:00
-- url     : https://prove2.me/theorems/b027e316-a563-5d9d-a561-126c04544de5
-- title:
--   Minor: telescope
-- statement:
--   The Minor construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L183-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L183-L201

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

theorem GlobalTheory.JointHarm.Minor.telescope (α : ℕ → ℕ) (hα : Antitone α) (a m : ℕ) :
    ∑ i ∈ Finset.range m, ((α i - α (i + 1) : ℕ) : ℂ) * (if a < i + 1 then 1 else 0) =
      if a ≤ m then (α a : ℂ) - α m else 0 := by sorry
