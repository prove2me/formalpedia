-- Prove2me | Theorems.hex_95.hex_8f.Thm_Formalism_DivisionValues_ConjugateWeightGram_mem_cmMax_iff_twist
-- name    : Formalism.DivisionValues.ConjugateWeightGram.mem_cmMax_iff_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:34:40.396276+00:00
-- url     : https://prove2.me/theorems/958f676d-2f3f-4c43-9d14-dc3bed5162b3
-- title:
--   Conjugate Weight Gram: mem cm Max iff twist
-- statement:
--   The Conjugate Weight Gram construction uses the mem cm Max iff twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/ConjugateWeightLatticeOfGeneral.lean#L554-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/ConjugateWeightLatticeOfGeneral.lean#L554-L562

import Mathlib
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_eb.hex_4c.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DivIntoDual
import Definitions.hex_8c.hex_42.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_BoundsChain
import Definitions.hex_e7.hex_5e.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_JwConj
import Definitions.hex_62.hex_13.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DualMu
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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
open RationalHermitianForm
open Formalism.DivisionValues.ConjugateWeightGram
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.DivisionValues.ConjugateWeightGram.mem_cmMax_iff_twist (a : K) : a ∈ cmMax K ↔ ∀ σ : K →+* ℂ, twist σ a = σ a := by sorry
