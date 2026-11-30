-- Prove2me | Theorems.hex_da.hex_0b.Thm_GroundTheory_Global_RationalSymbol_conjAt_apply_of_pow_eq_one
-- name    : GroundTheory.Global.RationalSymbol.conjAt_apply_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:39:50.287601+00:00
-- url     : https://prove2.me/theorems/da0b602e-095a-568b-adc9-026528ed3196
-- title:
--   Rational Symbol: conj At apply of pow eq one
-- statement:
--   The Rational Symbol construction uses the conj At apply of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L20-L30

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem GroundTheory.Global.RationalSymbol.conjAt_apply_of_pow_eq_one (w : InfinitePlace L) {ζ : L} {n : ℕ} (hn : n ≠ 0)
    (hζ : ζ ^ n = 1) : conjAt ℚ w ζ = ζ⁻¹ := by sorry
