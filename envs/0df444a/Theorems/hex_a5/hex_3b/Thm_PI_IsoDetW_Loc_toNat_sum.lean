-- Prove2me | Theorems.hex_a5.hex_3b.Thm_PI_IsoDetW_Loc_toNat_sum
-- name    : PI.IsoDetW.Loc.toNat_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:09:42.122385+00:00
-- url     : https://prove2.me/theorems/a53b673b-5636-4fdf-93e6-004c251b4af9
-- title:
--   Loc: to Nat sum
-- statement:
--   The Loc construction uses the to Nat sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IsometryDeterminant/LocalLat.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IsometryDeterminant/LocalLat.lean#L147-L151

import Mathlib
import Definitions.hex_d8.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_SpanSingletonAlgebraMap
import Definitions.hex_c3.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalPi
import Definitions.hex_24.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
omit [DecidableEq ι]

theorem PI.IsoDetW.Loc.toNat_sum (f : ι → ℕ∞) (hf : ∀ i, f i ≠ ⊤) : (∑ i, f i).toNat = ∑ i, (f i).toNat := by sorry
