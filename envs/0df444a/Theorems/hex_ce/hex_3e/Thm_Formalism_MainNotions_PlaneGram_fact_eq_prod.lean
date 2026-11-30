-- Prove2me | Theorems.hex_ce.hex_3e.Thm_Formalism_MainNotions_PlaneGram_fact_eq_prod
-- name    : Formalism.MainNotions.PlaneGram.fact_eq_prod
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:44:21.448535+00:00
-- url     : https://prove2.me/theorems/ce3ed7c1-535d-491a-9283-35dbe603e10d
-- title:
--   Plane Gram: fact eq prod
-- statement:
--   The Plane Gram construction uses the fact eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L322-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L322-L324

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.PlaneGram.fact_eq_prod {σ : Type} [Fintype σ] (α : σ →₀ ℕ) : fact α = ∏ x, (α x).factorial := by sorry
