-- Prove2me | Theorems.hex_80.hex_15.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_apply_of_pow_eq_one
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_apply_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:44.04948+00:00
-- url     : https://prove2.me/theorems/8015d08a-ae4a-5c05-8617-75ca07f60031
-- title:
--   Cyclotomic Symbol: idele Symbol diagonal apply of pow eq one
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol diagonal apply of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L19-L35

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Theorems.hex_b3.hex_a4.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_apply_of_pow_eq_one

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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_apply_of_pow_eq_one (a : Kˣ) {n : ℕ} (hn : n ≠ 0) {ζ : L}
    (hζ : ζ ^ n = 1) : ideleSymbol K L (diagonal K a) ζ = ζ := by sorry
