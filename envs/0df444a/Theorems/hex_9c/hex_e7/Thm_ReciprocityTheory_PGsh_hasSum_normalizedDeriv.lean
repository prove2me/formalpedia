-- Prove2me | Theorems.hex_9c.hex_e7.Thm_ReciprocityTheory_PGsh_hasSum_normalizedDeriv
-- name    : ReciprocityTheory.PGsh.hasSum_normalizedDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:08:34.91581+00:00
-- url     : https://prove2.me/theorems/9ce79053-47c7-48e6-adae-22409ee37649
-- title:
--   PGsh: has Sum normalized Deriv
-- statement:
--   The PGsh construction uses the has Sum normalized Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasSumNormalizedDeriv.lean#L18-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasSumNormalizedDeriv.lean#L18-L70

import Mathlib
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Function
open scoped Real Manifold Topology
open ReciprocityTheory ReciprocityTheory.PGsh
local notation "𝕢" => Periodic.qParam

theorem ReciprocityTheory.PGsh.hasSum_normalizedDeriv {F : ℍ → ℂ} {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (F τ)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) * c m) • 𝕢 1 τ ^ m)
      (Derivative.normalizedDerivOfComplex F τ) := by sorry
