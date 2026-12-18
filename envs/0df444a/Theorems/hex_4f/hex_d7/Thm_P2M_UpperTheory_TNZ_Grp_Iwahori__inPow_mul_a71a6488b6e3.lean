-- Prove2me | Theorems.hex_4f.hex_d7.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_mul_a71a6488b6e3
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_mul_a71a6488b6e3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:57:43.517621+00:00
-- url     : https://prove2.me/theorems/4fd79058-c810-5dc8-87e8-8d03f7725167
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  in Pow mul a71a6488b6e3: P2 M Upper Theory TNZ Grp Iwahori  in Pow mul a71a6488b6e3
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  in Pow mul a71a6488b6e3 construction uses the P2 M Upper Theory TNZ Grp Iwahori  in Pow mul a71a6488b6e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L21-L24

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.Iwahori₂

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_mul_a71a6488b6e3 {a b : ℕ} {x y : k} (hx : InPow a x) (hy : InPow b y) : InPow (a + b) (x * y) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«inPow_mul» := P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_mul_a71a6488b6e3
