-- Prove2me | Theorems.hex_a3.hex_fd.Thm_P2M_PositivityTheory_RgBcC_Cxb_map_comp__52544e1dfef0
-- name    : P2M_PositivityTheory_RgBcC_Cxb_map_comp__52544e1dfef0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:12.958697+00:00
-- url     : https://prove2.me/theorems/a3fda1e8-21ba-5100-a8b3-856768248db1
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb map comp  52544e1dfef0: P2 M Positivity Theory Rg Bc C Cxb map comp  52544e1dfef0
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb map comp  52544e1dfef0 construction uses the P2 M Positivity Theory Rg Bc C Cxb map comp  52544e1dfef0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ContractLeftMap.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ContractLeftMap.lean#L13-L17

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxb
open PositivityTheory.RgBcC
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_Cxb_map_comp__52544e1dfef0 {M N P : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P]
    [Module ℂ P] (f : N →ₗ[ℂ] P) (g : M →ₗ[ℂ] N) :
    ExteriorAlgebra.map (f ∘ₗ g) = (ExteriorAlgebra.map f).comp (ExteriorAlgebra.map g) := by sorry

alias «PositivityTheory».«RgBcC».«Cxb».«map_comp'» := P2M_PositivityTheory_RgBcC_Cxb_map_comp__52544e1dfef0
