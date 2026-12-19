-- Prove2me | Theorems.hex_b8.hex_de.Thm_UpperTheory_TNZ_Grp_P_Jmul_inPow_mono
-- name    : UpperTheory.TNZ.Grp.P_Jmul.inPow_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:33:34.550115+00:00
-- url     : https://prove2.me/theorems/b8de584f-ad4b-56e3-b5b2-88591b898835
-- title:
--   P Jmul: in Pow mono
-- statement:
--   The P Jmul construction uses the in Pow mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L20-L22

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_da.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_P_Jmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem UpperTheory.TNZ.Grp.P_Jmul.inPow_mono {a b : ℕ} (hab : a ≤ b) {x : k} (hx : InPow b x) : InPow a x := by sorry
