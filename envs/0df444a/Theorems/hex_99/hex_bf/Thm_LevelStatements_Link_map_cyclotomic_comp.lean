-- Prove2me | Theorems.hex_99.hex_bf.Thm_LevelStatements_Link_map_cyclotomic_comp
-- name    : LevelStatements.Link.map_cyclotomic_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:37.624541+00:00
-- url     : https://prove2.me/theorems/99bfa93a-7487-44f0-b3a3-7099e9ffec3c
-- title:
--   Link: map cyclotomic comp
-- statement:
--   The Link construction uses the map cyclotomic comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PowValMemPrimitiveRoots.lean#L87-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PowValMemPrimitiveRoots.lean#L87-L100

import Mathlib
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Definitions.hex_ed.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PowValMemPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Link
open PowerSeries

theorem LevelStatements.Link.map_cyclotomic_comp {O LL : Type} [CommRing O] [Field LL] [CharZero LL] [Algebra O LL]
    (ρ : PowerSeries O →ₐ[O] PowerSeries LL) (ζ : LL) (hρ : 1 + ρ X = C ζ * exp LL) (m : ℕ) :
    ρ (((Polynomial.cyclotomic m O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O) =
      Polynomial.aeval (C ζ * exp LL) (Polynomial.cyclotomic m LL) := by sorry
