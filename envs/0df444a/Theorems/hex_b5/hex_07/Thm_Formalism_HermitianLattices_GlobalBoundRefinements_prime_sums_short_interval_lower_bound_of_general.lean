-- Prove2me | Theorems.hex_b5.hex_07.Thm_Formalism_HermitianLattices_GlobalBoundRefinements_prime_sums_short_interval_lower_bound_of_general
-- name    : Formalism.HermitianLattices.GlobalBoundRefinements.prime_sums_short_interval_lower_bound_of_general
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:42:16.33255+00:00
-- url     : https://prove2.me/theorems/b5077b22-39b7-4a6a-9db3-f027d793745f
-- title:
--   Global Bound Refinements: prime sums short interval lower bound of general
-- statement:
--   The Global Bound Refinements construction uses the prime sums short interval lower bound of general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/GlobalBoundRefinements.lean#L473-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/GlobalBoundRefinements.lean#L473-L486

import Mathlib
import Definitions.hex_70.hex_ef.Def_Formalism_GL3MeanSquares_InvNormSqConjRatioPowIdentities
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ce.hex_19.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ConditionIffDualEqFunctional
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_13.hex_77.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_GlobalBoundRefinements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.GlobalBoundRefinements

theorem Formalism.HermitianLattices.GlobalBoundRefinements.prime_sums_short_interval_lower_bound_of_general : ShortIntervalLowerBound → Formalism.HermitianLattices.GL2PrimeSums.ShortIntervalLowerBound := by sorry
