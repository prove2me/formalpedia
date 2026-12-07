-- Prove2me | Theorems.hex_8b.hex_41.Thm_GlobalTheory_Mem_Col2_TC_StepZero_bwA
-- name    : GlobalTheory.Mem.Col2.TC.StepZero.bwA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:45:20.822865+00:00
-- url     : https://prove2.me/theorems/8b41310b-8413-59b1-a8a5-b43b444cb1b4
-- title:
--   Step Zero: bw A
-- statement:
--   The Step Zero construction uses the bw A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L305-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L305-L331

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
include hOk

theorem GlobalTheory.Mem.Col2.TC.StepZero.bwA (e : ((I.fm l u I.mu0).lat 0).V ≃ₗ[B.LL] ((I.fm l u a).lat 0).V)
    (he : ∀ x, (I.fm l u a).emb 0 (e x) = (I.cols l).e0Tw u a ((I.fm l u I.mu0).emb 0 x)) (w : B.places.Pl) (v : (I.atIn u a).ST)
    (x : ((I.fm l u I.mu0).lat 0).V) : e x ∈ (I.fm l u a).Bw 0 w v ↔ x ∈ (I.fm l u I.mu0).Bw 0 w v := by sorry
