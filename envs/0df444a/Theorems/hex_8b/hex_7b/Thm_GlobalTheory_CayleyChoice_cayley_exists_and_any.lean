-- Prove2me | Theorems.hex_8b.hex_7b.Thm_GlobalTheory_CayleyChoice_cayley_exists_and_any
-- name    : GlobalTheory.CayleyChoice.cayley_exists_and_any
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:09:21.143615+00:00
-- url     : https://prove2.me/theorems/8b7b53af-7452-44bd-88f3-1b401a2c5849
-- title:
--   Cayley Choice: cayley exists and any
-- statement:
--   The Cayley Choice construction uses the cayley exists and any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CayleyExistsAndAny.lean#L192-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CayleyExistsAndAny.lean#L192-L252

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal

theorem GlobalTheory.CayleyChoice.cayley_exists_and_any : ∀ (k r : ℕ),
    (1 ≤ k → ∃ Q, _root_.PI.UpqRep.IsCayleyU k r (_root_.PI.BesselPeriodGGP.eps48 k r) Q) ∧
    ∀ (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ)
      (R : _root_.BranchingSupport.Rep k r),
      R.IsDS ε mu → ∀ Q, _root_.PI.UpqRep.IsCayleyU k r ε Q →
        _root_.PI.UpqRep.IsDS ε mu (fun g => R.σ (Q⁻¹ * g * Q)) := by sorry
