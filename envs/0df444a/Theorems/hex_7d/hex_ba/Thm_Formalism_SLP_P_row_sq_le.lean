-- Prove2me | Theorems.hex_7d.hex_ba.Thm_Formalism_SLP_P_row_sq_le
-- name    : Formalism.SLP.P.row_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T10:29:06.650807+00:00
-- url     : https://prove2.me/theorems/7dba1563-4157-449d-b315-17f3081a7864
-- title:
--   P: row sq le
-- statement:
--   The P construction uses the row sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HyperbolicPlaceProducts/SubgroupIndexCounts/SesquilinearDeterminantHolds.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HyperbolicPlaceProducts/SubgroupIndexCounts/SesquilinearDeterminantHolds.lean#L14-L43

import Mathlib
import Definitions.hex_ee.hex_cd.Def_Formalism_HyperbolicPlaceProducts_Statement
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_fb.hex_9e.Def_Formalism_HyperbolicPlaceProducts_SubgroupIndexCounts_SesquilinearDeterminantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset ComplexConjugate
noncomputable section
open Formalism Formalism.SLP Formalism.SLP.P
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

theorem Formalism.SLP.P.row_sq_le (B : V₁ →ₗ[ℂ] V₂ →ₗ⋆[ℂ] ℂ) (c : ℝ) (hB : ∀ x y, ‖B x y‖ ≤ c * ‖x‖ * ‖y‖)
    {m : ℕ} (x : V₁) (hx : ‖x‖ = 1) (f : Fin m → V₂) (hf : Orthonormal ℂ f) :
    ∑ l, ‖B x (f l)‖ ^ 2 ≤ c ^ 2 := by sorry
