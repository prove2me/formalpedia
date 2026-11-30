-- Prove2me | Theorems.hex_cf.hex_59.Thm_GlobalTheory_InvDecay_dot_embR_single
-- name    : GlobalTheory.InvDecay.dot_embR_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:13:15.669915+00:00
-- url     : https://prove2.me/theorems/cf59887a-2d33-5f90-9ff1-01e637e9ca27
-- title:
--   Inv Decay: dot emb R single
-- statement:
--   The Inv Decay construction uses the dot emb R single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L48-L58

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

theorem GlobalTheory.InvDecay.dot_embR_single {N : ℕ} (z : Fin N → AF F) (l : Fin N) (y : mixedEmbedding.mixedSpace F) :
    z ⬝ᵥ embR (Pi.single l y) = pairA F (fstA F (z l) * (eM F).symm y) 0 := by sorry
