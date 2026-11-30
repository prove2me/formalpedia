-- Prove2me | Theorems.hex_7f.hex_0e.Thm_Formalism_ZeroFreeDirichlet_exists_taylor_truncation_order
-- name    : Formalism.ZeroFreeDirichlet.exists_taylor_truncation_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:42:36.823412+00:00
-- url     : https://prove2.me/theorems/7f0e61b6-14fb-4247-b5e6-61f8c8df1862
-- title:
--   Zero Free Dirichlet: exists taylor truncation order
-- statement:
--   The Zero Free Dirichlet construction uses the exists taylor truncation order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/BqKeyOf.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/BqKeyOf.lean#L20-L45

import Definitions.hex_22.hex_6e.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_IteratedDerivLseriesAlternatingNonneg
import Definitions.hex_20.hex_03.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_BqKeyOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open scoped ComplexOrder Nat
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.exists_taylor_truncation_order (T : ℝ) (hT : 1 ≤ T) :
    ∃ M : ℕ, 1 ≤ M ∧ T * (3 / 4 : ℝ) ^ M ≤ 1 ∧ (M : ℝ) ≤ Real.log T / Real.log (4 / 3) + 2 := by sorry
