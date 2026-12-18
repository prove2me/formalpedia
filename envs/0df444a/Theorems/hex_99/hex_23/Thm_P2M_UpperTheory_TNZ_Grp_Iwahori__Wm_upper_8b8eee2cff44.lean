-- Prove2me | Theorems.hex_99.hex_23.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_upper_8b8eee2cff44
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_upper_8b8eee2cff44
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:56:45.513259+00:00
-- url     : https://prove2.me/theorems/99231f27-ed5a-5697-a40e-0bd98bb8750b
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  Wm upper 8b8eee2cff44: P2 M Upper Theory TNZ Grp Iwahori  Wm upper 8b8eee2cff44
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  Wm upper 8b8eee2cff44 construction uses the P2 M Upper Theory TNZ Grp Iwahori  Wm upper 8b8eee2cff44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L103-L106

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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
variable {G}

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_upper_8b8eee2cff44 (M : Matrix (Fin n) (Fin n) 𝒪[k]) (i l : Fin n) (h : G.bl i < G.bl l) : Wm G M i l = 0 := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«Wm_upper» := P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_upper_8b8eee2cff44
