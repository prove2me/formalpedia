-- Prove2me | Theorems.hex_7f.hex_aa.Thm_Formalism_HermitianLattices_ZeroFreeRegionGL2_eventually_affine_log_le_rpow
-- name    : Formalism.HermitianLattices.ZeroFreeRegionGL2.eventually_affine_log_le_rpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:40:52.101807+00:00
-- url     : https://prove2.me/theorems/7faa2f9a-2285-414d-ba1d-8104ea0fcd82
-- title:
--   Zero Free Region GL2: eventually affine log le rpow
-- statement:
--   The Zero Free Region GL2 construction uses the eventually affine log le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/SecondEstimateOfHypothesis.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/SecondEstimateOfHypothesis.lean#L59-L64

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Formalism_GL3MeanSquares_SecondEstimateOfIntervalHypothesis
import Definitions.hex_b5.hex_72.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SecondEstimateOfHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.ZeroFreeRegionGL2

theorem Formalism.HermitianLattices.ZeroFreeRegionGL2.eventually_affine_log_le_rpow (a P Q s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, P + Q * Real.log x ≤ s * x ^ a := by sorry
