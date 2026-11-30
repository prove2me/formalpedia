-- Prove2me | Theorems.hex_63.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_order_unit
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_order_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:25.752851+00:00
-- url     : https://prove2.me/theorems/6356518c-16c4-4a4e-8bc8-afb2700fcba6
-- title:
--   Frobenius Power Series: Cont M order unit
-- statement:
--   The Frobenius Power Series construction uses the Cont M order unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L69-L73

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_order_unit {K : Type*} [Field K] {w : K⟦X⟧} (hw : IsUnit w) : w.order = 0 := by sorry
