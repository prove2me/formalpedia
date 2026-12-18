-- Prove2me | Theorems.hex_8c.hex_ff.Thm_UpperTheory_TNZ_Grp_step_jacImage
-- name    : UpperTheory.TNZ.Grp.step_jacImage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:33:05.293006+00:00
-- url     : https://prove2.me/theorems/8cfff67b-865a-506a-8258-0d0c273dc071
-- title:
--   Grp: step jac Image
-- statement:
--   The Grp construction uses the step jac Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetImage.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetImage.lean#L30-L34

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_75.hex_47.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.step_jacImage {n : ℕ} (G : Grp k n) : JacquetImageProp G := by sorry
