-- Prove2me | Theorems.hex_cb.hex_7e.Thm_UpperTheory_V_Lit_Dr_matSmooth
-- name    : UpperTheory.V.Lit.Dr.matSmooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:32:19.295659+00:00
-- url     : https://prove2.me/theorems/cb7e474d-3d25-52fd-84e7-005cfef06963
-- title:
--   Dr: mat Smooth
-- statement:
--   The Dr construction uses the mat Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/MatSmooth.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/MatSmooth.lean#L63-L70

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_d1.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_MatSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.Lit.Dr.matSmooth : MatSmooth := by sorry
