-- Prove2me | Theorems.hex_a4.hex_63.Thm_GlobalTheory_Mem_R3_SelC_colRecC_ev_bijective
-- name    : GlobalTheory.Mem.R3.SelC.colRecC_ev_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:29.215972+00:00
-- url     : https://prove2.me/theorems/a463930d-0fa5-5075-98d5-2c4c49526b3e
-- title:
--   Sel C: col Rec C ev bijective
-- statement:
--   The Sel C construction uses the col Rec C ev bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColRecCEvBijective.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColRecCEvBijective.lean#L78-L81

import Mathlib
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_Divisibility_ColPins
import Definitions.hex_8d.hex_c8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_EvRowSurjective
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationDatumOkBaseTuple
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColRecCEvBijective
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Indef GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.SelC
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (h : I.Ok) (hp : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (ht : I.IsTw) (hJ : ColIn.JetsIn I)
  (χ : Submodule (𝓞 B.host.E) B.host.E → ℂ) (hχ : ∀ 𝔞, TaylorLogMetric.N1 (I.rec7 l Z) 𝔞 → χ 𝔞 = I.chi 𝔞)
  (hX : B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc B X → B.LL)) (tr : TrI B X)

theorem GlobalTheory.Mem.R3.SelC.colRecC_ev_bijective (Zs : DefSub (famC I hX U Xg tr).fam3.amb3) (t : TupU I U) :
    Function.Bijective ((colRecC h hp l Z ht hJ χ hχ hX U Xg tr).ev Zs t) := by sorry
