-- Prove2me | Theorems.hex_7c.hex_58.Thm_GlobalTheory_LeviCT_finiteDimensional_slices
-- name    : GlobalTheory.LeviCT.finiteDimensional_slices
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:24:04.373684+00:00
-- url     : https://prove2.me/theorems/7c580a71-eb56-539e-a939-1c2a97c36357
-- title:
--   Levi CT: finite Dimensional slices
-- statement:
--   The Levi CT construction uses the finite Dimensional slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalAutomorphicFormsGL.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalAutomorphicFormsGL.lean#L36-L48

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_cc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelStatement
import Definitions.hex_80.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelInductionStatement
import Definitions.hex_0f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalAutomorphicFormsGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviCT

theorem GlobalTheory.LeviCT.finiteDimensional_slices {M₁ M₂ : Type} (V₁ : Submodule ℂ (M₁ → ℂ)) (V₂ : Submodule ℂ (M₂ → ℂ))
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] : FiniteDimensional ℂ (slices V₁ V₂) := by sorry
