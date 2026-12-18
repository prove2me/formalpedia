-- Prove2me | Theorems.hex_56.hex_c0.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__det_Wm_c067c5f7adf1
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__det_Wm_c067c5f7adf1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:23:39.046691+00:00
-- url     : https://prove2.me/theorems/56c085e7-a1d2-58ad-8a92-54737eac1602
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  det Wm c067c5f7adf1: P2 M Upper Theory TNZ Grp Iwahori  det Wm c067c5f7adf1
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  det Wm c067c5f7adf1 construction uses the P2 M Upper Theory TNZ Grp Iwahori  det Wm c067c5f7adf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L113-L123

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__det_Wm_c067c5f7adf1 (M : Matrix (Fin n) (Fin n) 𝒪[k]) : (Wm G M).det = 1 := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«det_Wm» := P2M_UpperTheory_TNZ_Grp_Iwahori__det_Wm_c067c5f7adf1
