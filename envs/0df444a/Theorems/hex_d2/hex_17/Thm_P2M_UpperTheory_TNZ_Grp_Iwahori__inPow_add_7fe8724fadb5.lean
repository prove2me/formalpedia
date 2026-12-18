-- Prove2me | Theorems.hex_d2.hex_17.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_add_7fe8724fadb5
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_add_7fe8724fadb5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:52:49.050957+00:00
-- url     : https://prove2.me/theorems/d217912a-1e6e-524c-9187-979711b6bb7d
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  in Pow add 7fe8724fadb5: P2 M Upper Theory TNZ Grp Iwahori  in Pow add 7fe8724fadb5
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  in Pow add 7fe8724fadb5 construction uses the P2 M Upper Theory TNZ Grp Iwahori  in Pow add 7fe8724fadb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L26-L29

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_add_7fe8724fadb5 {a : ℕ} {x y : k} (hx : InPow a x) (hy : InPow a y) : InPow a (x + y) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«inPow_add» := P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_add_7fe8724fadb5
