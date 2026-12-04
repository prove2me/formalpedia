-- Prove2me | Theorems.hex_b0.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_exists_ideleSymbol_eq_restrictNormal
-- name    : GroundTheory.Global.CyclotomicSymbol.exists_ideleSymbol_eq_restrictNormal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:39.317252+00:00
-- url     : https://prove2.me/theorems/b0b8c307-6517-5172-89c2-92f15871bc54
-- title:
--   Cyclotomic Symbol: exists idele Symbol eq restrict Normal
-- statement:
--   The Cyclotomic Symbol construction uses the exists idele Symbol eq restrict Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L107-L112

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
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
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield
variable (K F : FiniteSubfield)
variable [IsGalois ℚ F.1]
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]

theorem GroundTheory.Global.CyclotomicSymbol.exists_ideleSymbol_eq_restrictNormal {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} (hg : g ∈ K.1.fixingSubgroup) :
    ∃ x : IdeleGroup K.1, ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x) = g.restrictNormal F.1 := by sorry
