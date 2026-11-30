-- Prove2me | Theorems.hex_4c.hex_1c.Thm_Formalism_MainNotions_ShortIntervalPrimes_fam_sizes
-- name    : Formalism.MainNotions.ShortIntervalPrimes.fam_sizes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:13.913918+00:00
-- url     : https://prove2.me/theorems/4c1cbf69-213d-562c-aa39-0a920cab384a
-- title:
--   Short Interval Primes: fam sizes
-- statement:
--   The Short Interval Primes construction uses the fam sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ShortIntervalPrimes.lean#L350-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ShortIntervalPrimes.lean#L350-L366

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField Filter Topology MeasureTheory
variable {eps : ℝ}

theorem Formalism.MainNotions.ShortIntervalPrimes.fam_sizes (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (x ^ (2 + 8 * eps - eps / 100) ≤ ((Fm.D x i).R.n : ℝ) ∧
      ((Fm.D x i).R.n : ℝ) ≤ x ^ (2 + 8 * eps + eps / 100)) ∧
    (x ^ (-(eps / 100)) * Real.sqrt (x * x ^ (-(eps / 8))) ≤ ((Fm.D x i).R.m : ℝ) ∧
      ((Fm.D x i).R.m : ℝ) ≤ x ^ (eps / 100) * Real.sqrt (x * x ^ (-(eps / 8)))) ∧
    (x ^ (9 / 2 + 10 * eps - eps / 100) ≤ ((Fm.D x i).R.k : ℝ) ∧
      ((Fm.D x i).R.k : ℝ) ≤ x ^ (9 / 2 + 10 * eps + eps / 100)) := by sorry
