-- Prove2me | Theorems.hex_a2.hex_53.Thm_GlobalTheory_Mem_Col2_TC_StepZero_upTA
-- name    : GlobalTheory.Mem.Col2.TC.StepZero.upTA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:46:11.116842+00:00
-- url     : https://prove2.me/theorems/a25365b3-61e0-5a74-b830-c56f890bfbea
-- title:
--   Step Zero: up TA
-- statement:
--   The Step Zero construction uses the up TA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L245-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L245-L249

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)

theorem GlobalTheory.Mem.Col2.TC.StepZero.upTA (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) (x : ((I.atIn u a).A 0).lv v (I.eCls0 l u a c))
    (h1 : ((I.atIn u a).A 0).fv v (I.eCls0 l u a c) x = 1) :
    (I.stp u a 0).trTo B.fields.emb B.embLL (I.eCls0 l u a c).1 (((I.atIn u a).A 0).upPt v (I.eCls0 l u a c) x) =
      (I.stp u I.mu0 0).trTo B.fields.emb B.embLL c.1 (((I.atIn u I.mu0).A 0).upPt v c (eLvA I hOk l u a v c x)) := by sorry
