-- Prove2me | Theorems.hex_79.hex_df.Thm_GroundTheory_Global_CyclotomicSymbol_exists_restrictNormal_eq_ideleSymbol
-- name    : GroundTheory.Global.CyclotomicSymbol.exists_restrictNormal_eq_ideleSymbol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:38.991479+00:00
-- url     : https://prove2.me/theorems/79dfbe11-41c4-554b-b6c1-2aeb02e43751
-- title:
--   Cyclotomic Symbol: exists restrict Normal eq idele Symbol
-- statement:
--   The Cyclotomic Symbol construction uses the exists restrict Normal eq idele Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L99-L105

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

theorem GroundTheory.Global.CyclotomicSymbol.exists_restrictNormal_eq_ideleSymbol (x : IdeleGroup K.1) :
    ∃ g ∈ K.1.fixingSubgroup,
      g.restrictNormal F.1 = ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x) := by sorry
