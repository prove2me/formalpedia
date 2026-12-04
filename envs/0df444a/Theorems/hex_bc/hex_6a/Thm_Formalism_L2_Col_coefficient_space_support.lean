-- Prove2me | Theorems.hex_bc.hex_6a.Thm_Formalism_L2_Col_coefficient_space_support
-- name    : Formalism.L2.Col.coefficient_space_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:04:52.33179+00:00
-- url     : https://prove2.me/theorems/bc6a1f8d-0a1e-5515-bf5a-942e270964c6
-- title:
--   Col: coefficient space support
-- statement:
--   The Col construction uses the coefficient space support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L87-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L87-L106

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
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.coefficient_space_support (K : Type) [Field K] (lam : ι → DomWeight n) {F : Pol K ι n} (hF : F ∈ VV K lam) :
    ∀ m, coeff m F ≠ 0 → MonOK lam m := by sorry
