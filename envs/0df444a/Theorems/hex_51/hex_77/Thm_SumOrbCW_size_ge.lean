-- Prove2me | Theorems.hex_51.hex_77.Thm_SumOrbCW_size_ge
-- name    : SumOrbCW.size_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:28.614365+00:00
-- url     : https://prove2.me/theorems/5177b368-6694-5688-95d4-184fb91a9f48
-- title:
--   Sum Orb CW: size ge
-- statement:
--   The Sum Orb CW construction uses the size ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitSumCount/SizeGe.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitSumCount/SizeGe.lean#L15-L23

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
import Definitions.hex_9a.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW
variable {D : D7}

theorem SumOrbCW.size_ge {L : SizeData₂ D} {X : Inst D L} {E : Formalism.MainNotions.OrbitPlaces.Ent D} (hS : Formalism.MainNotions.OrbitPlaces.Shape D L X E)
    (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (z : Bool × HH D) :
    ((D.R.k : ℝ) - 1) * wPl D (i + 1) z ≤ E.size u i z := by sorry
