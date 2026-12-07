-- Prove2me | Theorems.hex_9f.hex_25.Thm_P2M_GlobalTheory_Mem_Col2_TC_StepZero_dnPt_deco__bce88be69305
-- name    : P2M_GlobalTheory_Mem_Col2_TC_StepZero_dnPt_deco__bce88be69305
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:45.128095+00:00
-- url     : https://prove2.me/theorems/9f256f82-ef70-5041-b719-404634720346
-- title:
--   P2 M Global Theory Mem Col2 TC Step Zero dn Pt deco  bce88be69305: P2 M Global Theory Mem Col2 TC Step Zero dn Pt deco  bce88be69305
-- statement:
--   The P2 M Global Theory Mem Col2 TC Step Zero dn Pt deco  bce88be69305 construction uses the P2 M Global Theory Mem Col2 TC Step Zero dn Pt deco  bce88be69305 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L168-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L168-L174

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn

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

theorem P2M_GlobalTheory_Mem_Col2_TC_StepZero_dnPt_deco__bce88be69305 (u : B.Word) (a : I.ι) (hT : ((I.atIn u a).A 0).Tied (I.atIn u a).T)
    (c : (I.stp u a 0).Cl) (P : (I.atIn u a).ST) (g : Module.Dual (Res P.1) (((I.atIn u a).A 0).lk P c)) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).dnPt P c g).1.1.deco =
      (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep c).1.1.deco.dn P (TDat.extF _ P.1 g) := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«StepZero».«dnPt_deco'» := P2M_GlobalTheory_Mem_Col2_TC_StepZero_dnPt_deco__bce88be69305
