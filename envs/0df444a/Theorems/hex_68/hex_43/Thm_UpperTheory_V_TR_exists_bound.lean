-- Prove2me | Theorems.hex_68.hex_43.Thm_UpperTheory_V_TR_exists_bound
-- name    : UpperTheory.V.TR.exists_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:45.222297+00:00
-- url     : https://prove2.me/theorems/68435d37-87df-5064-9957-5664331f68a1
-- title:
--   TR: exists bound
-- statement:
--   The TR construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L117-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L117-L143

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_CuspRep_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]

theorem UpperTheory.V.TR.exists_bound (ψ : (ι → ℝ)ˣ →* ℂˣ) (hψ : Continuous ψ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (u : (ι → ℝ)ˣ) (B : ℝ), 1 ≤ B → ‖(u : ι → ℝ)‖ ≤ B → ‖((u⁻¹ : (ι → ℝ)ˣ) : ι → ℝ)‖ ≤ B →
      ‖((ψ u : ℂˣ) : ℂ)‖ ≤ C * B ^ N := by sorry
