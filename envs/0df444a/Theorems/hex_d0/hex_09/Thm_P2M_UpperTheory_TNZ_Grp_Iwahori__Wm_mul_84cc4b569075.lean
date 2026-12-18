-- Prove2me | Theorems.hex_d0.hex_09.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_mul_84cc4b569075
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_mul_84cc4b569075
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:51:36.59971+00:00
-- url     : https://prove2.me/theorems/d009135b-3406-5927-8d7f-9122916570d3
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  Wm mul 84cc4b569075: P2 M Upper Theory TNZ Grp Iwahori  Wm mul 84cc4b569075
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  Wm mul 84cc4b569075 construction uses the P2 M Upper Theory TNZ Grp Iwahori  Wm mul 84cc4b569075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L125-L145

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_mul_84cc4b569075 (M : Matrix (Fin n) (Fin n) 𝒪[k]) (i j : Fin n) (hij : G.bl j < G.bl i)
    (hu : IsUnit (M.submatrix (Subtype.val : Lt G (G.bl i) → Fin n) Subtype.val).det) :
    (Wm G M * M) i j = 0 := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«Wm_mul» := P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_mul_84cc4b569075
