-- Prove2me | Theorems.hex_91.hex_74.Thm_GroundTheory_Global_Quadratic_eq_one_or_eq_conj
-- name    : GroundTheory.Global.Quadratic.eq_one_or_eq_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:48.216201+00:00
-- url     : https://prove2.me/theorems/9174927d-6e89-534d-b8b0-487f72791ce9
-- title:
--   Quadratic: eq one or eq conj
-- statement:
--   The Quadratic construction uses the eq one or eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L21-L24

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.eq_one_or_eq_conj (σ : Gal(K/ℚ)) : σ = 1 ∨ σ = conj K := by sorry
