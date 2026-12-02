-- Prove2me | Theorems.hex_6f.hex_5b.Thm_GlobalTheory_SW_DblAdm_mem_tens_mul
-- name    : GlobalTheory.SW.DblAdm.mem_tens_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:26:57.828378+00:00
-- url     : https://prove2.me/theorems/6f5b4d3a-2877-5402-8d12-e00c72f29a98
-- title:
--   Dbl Adm: mem tens mul
-- statement:
--   The Dbl Adm construction uses the mem tens mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdmissibleDoubledHermitianThetaFamily.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdmissibleDoubledHermitianThetaFamily.lean#L31-L40

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}

theorem GlobalTheory.SW.DblAdm.mem_tens_mul {Λ : Lt E n} {K K' : Lt E r} {B : Matrix (Fin r) (Fin r) E} {a : E}
    (H : ∀ u ∈ K, a • (u ᵥ* B) ∈ K') {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ K) :
    a • (y * B) ∈ tens Λ K' := by sorry
