-- Prove2me | Theorems.hex_81.hex_74.Thm_UpperTheory_TNZ_Grp_P_Jmul_inPow_mul
-- name    : UpperTheory.TNZ.Grp.P_Jmul.inPow_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:32:52.008628+00:00
-- url     : https://prove2.me/theorems/8174462b-bc85-5464-8848-685ea1b2f8f5
-- title:
--   P Jmul: in Pow mul
-- statement:
--   The P Jmul construction uses the in Pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L24-L27

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_da.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_P_Jmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open UpperTheory.TNZ.Grp.P_Jmul

theorem UpperTheory.TNZ.Grp.P_Jmul.inPow_mul {a b : ℕ} {x y : k} (hx : InPow a x) (hy : InPow b y) : InPow (a + b) (x * y) := by sorry
