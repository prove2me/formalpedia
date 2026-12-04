-- Prove2me | Theorems.hex_6f.hex_21.Thm_Formalism_L2_Col_coeff_mem_of_mem_range
-- name    : Formalism.L2.Col.coeff_mem_of_mem_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:03:29.399796+00:00
-- url     : https://prove2.me/theorems/6f2130f1-561c-5797-bd67-4f235dcbfca7
-- title:
--   Col: coeff mem of mem range
-- statement:
--   The Col construction uses the coeff mem of mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L174-L178

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.Col.coeff_mem_of_mem_range {σ : Type} (R0 : Subring K) {P : MvPolynomial σ K} (hP : P ∈ (map (σ := σ) R0.subtype).range) (m : σ →₀ ℕ) :
    coeff m P ∈ R0 := by sorry
