-- Prove2me | Theorems.hex_cc.hex_a6.Thm_Formalism_VB_Cmp_exists_over_above_iff
-- name    : Formalism.VB.Cmp.exists_over_above_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:45:48.130542+00:00
-- url     : https://prove2.me/theorems/cca62310-1c9b-5f92-ba79-7254f6c2fb4a
-- title:
--   Cmp: exists over above iff
-- statement:
--   The Cmp construction uses the exists over above iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PrimeAboveExistence/LenEqPlaces.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PrimeAboveExistence/LenEqPlaces.lean#L65-L74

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

theorem Formalism.VB.Cmp.exists_over_above_iff (l : ℕ) [Fact l.Prime] :
    (∃ v : HeightOneSpectrum (𝓞 K), Formalism.ConjugateSelfDual.IsPlaceOver A v ∧ ((l : ℕ) : 𝓞 K) ∈ v.asIdeal) ↔
      A.valuation (l : Ω') < 1 := by sorry
