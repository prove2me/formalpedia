-- Prove2me | Theorems.hex_85.hex_8b.Thm_Formalism_ZeroFreeDirichlet_re_one_div_sub_zero_pos_bis
-- name    : Formalism.ZeroFreeDirichlet.re_one_div_sub_zero_pos_bis
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:38:24.731801+00:00
-- url     : https://prove2.me/theorems/858b1c25-d2f9-442a-b795-5b10757fd853
-- title:
--   Zero Free Dirichlet: re one div sub zero pos bis
-- statement:
--   The Zero Free Dirichlet construction uses the re one div sub zero pos bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/TwoRealOf.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/TwoRealOf.lean#L9-L22

import Definitions.hex_5e.hex_69.Def_Formalism_LandauZeroFreeBounds_NoZeroComplexOf
import Definitions.hex_53.hex_ca.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_TwoRealOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.re_one_div_sub_zero_pos_bis {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (ρ : ℂ)
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (σ : ℝ) (hσ : 1 < σ) :
    0 < (1 / ((σ : ℂ) + ((0 : ℝ) : ℂ) * I - ρ)).re := by sorry
