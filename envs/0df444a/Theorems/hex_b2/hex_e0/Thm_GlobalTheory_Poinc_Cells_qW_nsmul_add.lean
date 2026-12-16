-- Prove2me | Theorems.hex_b2.hex_e0.Thm_GlobalTheory_Poinc_Cells_qW_nsmul_add
-- name    : GlobalTheory.Poinc.Cells.qW_nsmul_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:42:14.822234+00:00
-- url     : https://prove2.me/theorems/b2e0b536-e967-5a3f-8d34-e5df0dd0fcc9
-- title:
--   Cells: q W nsmul add
-- statement:
--   The Cells construction uses the q W nsmul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L150-L155

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothConeStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cells

theorem GlobalTheory.Poinc.Cells.qW_nsmul_add {r : ℕ} (W : Matrix (Fin 8) (Fin 8) ℤ) (b b₀ : LinearMap.BilinForm ℤ (Fin r → ℤ)) (n : ℕ)
    (y : Fin 8 → Fin r → ℤ) : qW W (n • b + b₀) y = n * qW W b y + qW W b₀ y := by sorry
