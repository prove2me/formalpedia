-- Prove2me | Theorems.hex_da.hex_dc.Thm_Formalism_VB_Cmp_mem_ltIdeal
-- name    : Formalism.VB.Cmp.mem_ltIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:24.651239+00:00
-- url     : https://prove2.me/theorems/dadcae19-b122-4d75-9f56-e115cbe41b03
-- title:
--   Cmp: mem lt Ideal
-- statement:
--   The Cmp construction uses the mem lt Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PrimeAboveExistence/LenEqPlaces.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PrimeAboveExistence/LenEqPlaces.lean#L38-L38

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_d9.hex_ed.Def_Formalism_PrimeAboveExistence_LenEqPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.VB Formalism.VB.Cmp
variable {K Ω' : Type*} [Field K] [NumberField K] [Field Ω'] [Algebra K Ω'] (A : ValuationSubring Ω')

theorem Formalism.VB.Cmp.mem_ltIdeal (x : 𝓞 K) : x ∈ ltIdeal (K := K) A ↔ A.valuation (algebraMap K Ω' (x : K)) < 1 := by sorry
