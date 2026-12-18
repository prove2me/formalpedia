-- Prove2me | Theorems.hex_5d.hex_83.Thm_P2M_UpperTheory_TNZ_Grp_P_lamMul___last_f9f83f1c1201
-- name    : P2M_UpperTheory_TNZ_Grp_P_lamMul___last_f9f83f1c1201
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:01:36.336886+00:00
-- url     : https://prove2.me/theorems/5d838ebe-93ab-57ea-9046-5cc0874a4750
-- title:
--   P2 M Upper Theory TNZ Grp P lam Mul   last f9f83f1c1201: P2 M Upper Theory TNZ Grp P lam Mul   last f9f83f1c1201
-- statement:
--   The P2 M Upper Theory TNZ Grp P lam Mul   last f9f83f1c1201 construction uses the P2 M Upper Theory TNZ Grp P lam Mul   last f9f83f1c1201 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L46-L54

import Mathlib
import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_28.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamMul
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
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
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_lamMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem P2M_UpperTheory_TNZ_Grp_P_lamMul___last_f9f83f1c1201 (a : Fin G.s) (ha : ¬ (a : ℕ) + 1 < G.s) (g : GL (Fin n) k) :
    G.Δ a g = (g : Matrix (Fin n) (Fin n) k).det := by sorry

alias «UpperTheory».«TNZ».«Grp».«P_lamMul».«Δ_last» := P2M_UpperTheory_TNZ_Grp_P_lamMul___last_f9f83f1c1201
