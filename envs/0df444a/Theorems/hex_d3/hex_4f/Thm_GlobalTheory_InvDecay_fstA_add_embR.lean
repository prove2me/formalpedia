-- Prove2me | Theorems.hex_d3.hex_4f.Thm_GlobalTheory_InvDecay_fstA_add_embR
-- name    : GlobalTheory.InvDecay.fstA_add_embR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:13:14.968173+00:00
-- url     : https://prove2.me/theorems/d34ffb4c-a231-543d-801e-37401f61b745
-- title:
--   Inv Decay: fst A add emb R
-- statement:
--   The Inv Decay construction uses the fst A add emb R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L44-L46

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvDecay.fstA_add_embR {N : ℕ} (x : Fin N → AF F) (t : Fin N → mixedEmbedding.mixedSpace F) (l : Fin N) :
    fstA F ((x + embR t) l) = fstA F (x l) + (eM F).symm (t l) := by sorry
