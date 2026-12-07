-- Prove2me | Theorems.hex_b1.hex_0e.Thm_P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08
-- name    : P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:33.291692+00:00
-- url     : https://prove2.me/theorems/b10e5f46-b62c-5558-a562-ae38db133a1e
-- title:
--   P2 M Global Theory Mem Col2 TC Step Zero up Pt deco  6e63d8b80c08: P2 M Global Theory Mem Col2 TC Step Zero up Pt deco  6e63d8b80c08
-- statement:
--   The P2 M Global Theory Mem Col2 TC Step Zero up Pt deco  6e63d8b80c08 construction uses the P2 M Global Theory Mem Col2 TC Step Zero up Pt deco  6e63d8b80c08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L156-L166

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X)

theorem P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08 (u : B.Word) (a : I.ι) (hA : ((I.atIn u a).A 0).Ok (I.atIn u a).T) (hT : ((I.atIn u a).A 0).Tied (I.atIn u a).T)
    (c : (I.stp u a 0).Cl) (P : (I.atIn u a).ST) (x : ((I.atIn u a).A 0).lv P c) (h1 : ((I.atIn u a).A 0).fv P c x = 1) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).upPt P c x).1.1.deco =
      (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep c).1.1.deco.up P ((B.T u : ℕ) : 𝓞 B.fields.E)
        ((Quotient.out x : ((I.atIn u a).A 0).N c.1 ((I.stp u a 0).rep c)) : Fin (B.R.N 0) → B.fields.E) := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«StepZero».«upPt_deco'» := P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08
