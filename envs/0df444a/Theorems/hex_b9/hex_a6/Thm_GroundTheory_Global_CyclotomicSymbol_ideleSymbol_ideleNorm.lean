-- Prove2me | Theorems.hex_b9.hex_a6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_ideleNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:44.151158+00:00
-- url     : https://prove2.me/theorems/b9a62a6d-b34d-5b58-8693-c5f4553e0439
-- title:
--   Cyclotomic Symbol: idele Symbol idele Norm
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol idele Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicCompositum.lean#L94-L97

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm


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

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_ideleNorm (x : IdeleGroup K.1) :
    ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x) =
      ((ideleSymbol K.1 (compositum K F).1 x).restrictScalars ℚ).restrictNormal F.1 := by sorry
