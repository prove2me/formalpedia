-- Prove2me | Theorems.hex_cf.hex_4f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_dvd_iff_residue
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_dvd_iff_residue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:15.131815+00:00
-- url     : https://prove2.me/theorems/cf4ff7e6-bda5-4fbd-8424-3e03aa33652f
-- title:
--   Frobenius Power Series: Cont M dvd iff residue
-- statement:
--   The Frobenius Power Series construction uses the Cont M dvd iff residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L13-L15

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_dvd_iff_residue {ϖ : O} (hϖ : Irreducible ϖ) (a : O) :
    ϖ ∣ a ↔ IsLocalRing.residue O a = 0 := by sorry
