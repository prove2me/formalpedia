-- Prove2me | Theorems.hex_d7.hex_e6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:43:57.737531+00:00
-- url     : https://prove2.me/theorems/d7e69a75-8a1a-52ed-a626-1df491ecfb12
-- title:
--   Cyclotomic Symbol: idele Symbol diagonal eq one
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol diagonal eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L37-L41

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Theorems.hex_11.hex_2d.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_eq_one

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

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one (S : Set ℕ) [IsCyclotomicExtension S K L] (a : Kˣ) :
    ideleSymbol K L (diagonal K a) = 1 := by sorry
