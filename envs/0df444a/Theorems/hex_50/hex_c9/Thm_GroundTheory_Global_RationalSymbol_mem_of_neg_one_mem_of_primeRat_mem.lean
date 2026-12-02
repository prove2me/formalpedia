-- Prove2me | Theorems.hex_50.hex_c9.Thm_GroundTheory_Global_RationalSymbol_mem_of_neg_one_mem_of_primeRat_mem
-- name    : GroundTheory.Global.RationalSymbol.mem_of_neg_one_mem_of_primeRat_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:52.630725+00:00
-- url     : https://prove2.me/theorems/50c9ea14-fe41-58e3-b67e-7181fe880da2
-- title:
--   Rational Symbol: mem of neg one mem of prime Rat mem
-- statement:
--   The Rational Symbol construction uses the mem of neg one mem of prime Rat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L204-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L204-L244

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

theorem GroundTheory.Global.RationalSymbol.mem_of_neg_one_mem_of_primeRat_mem (H : Subgroup ℚˣ) (hneg : -1 ∈ H)
    (hp : ∀ v, primeRat v ∈ H) (a : ℚˣ) : a ∈ H := by sorry
