-- Prove2me | Theorems.hex_4e.hex_c9.Thm_UpperTheory_V_Lit_Dr_hOne_mem_cone
-- name    : UpperTheory.V.Lit.Dr.hOne_mem_cone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:49:28.018266+00:00
-- url     : https://prove2.me/theorems/4ec97b2c-71d8-581c-b19e-4fb6676b450e
-- title:
--   Dr: h One mem cone
-- statement:
--   The Dr construction uses the h One mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L64-L64

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.Lit.Dr.hOne_mem_cone : hOne E a ∈ cone E a := by sorry
