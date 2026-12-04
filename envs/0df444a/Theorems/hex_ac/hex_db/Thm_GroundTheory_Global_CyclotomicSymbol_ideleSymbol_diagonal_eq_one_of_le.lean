-- Prove2me | Theorems.hex_ac.hex_db.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one_of_le
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:43.311944+00:00
-- url     : https://prove2.me/theorems/acdb6dd3-c6e7-5021-b0f0-b463876ada56
-- title:
--   Cyclotomic Symbol: idele Symbol diagonal eq one of le
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol diagonal eq one of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L55-L58

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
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
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)] [IsMulCommutative (M ≃ₐ[K] M)]

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_le (S : Set ℕ) [IsCyclotomicExtension S K M] (a : Kˣ) :
    ideleSymbol K L (diagonal K a) = 1 := by sorry
