-- Prove2me | Theorems.hex_82.hex_4d.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_herm_of_pos
-- name    : Formalism.DivisionValues.FinitelyNonzeroLinear.herm_of_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:53:18.505795+00:00
-- url     : https://prove2.me/theorems/824d4113-1266-41cf-afc7-e7d0b494ccf9
-- title:
--   Finitely Nonzero Linear: herm of pos
-- statement:
--   The Finitely Nonzero Linear construction uses the herm of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/CommutingTwist.lean#L269-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/CommutingTwist.lean#L269-L274

import Mathlib
import Definitions.hex_74.hex_18.Def_Formalism_QuotientMetricDivisors_EigenRatHermLcv
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.FinitelyNonzeroLinear
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.DivisionValues.FinitelyNonzeroLinear.herm_of_pos {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {n : ℕ}
    {H : Matrix (Fin n) (Fin n) K} (hpos : (H.map v0.embedding).PosDef) : Hᴴ = H := by sorry
