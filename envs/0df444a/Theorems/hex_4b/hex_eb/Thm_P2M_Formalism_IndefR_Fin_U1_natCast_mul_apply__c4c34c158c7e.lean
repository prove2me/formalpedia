-- Prove2me | Theorems.hex_4b.hex_eb.Thm_P2M_Formalism_IndefR_Fin_U1_natCast_mul_apply__c4c34c158c7e
-- name    : P2M_Formalism_IndefR_Fin_U1_natCast_mul_apply__c4c34c158c7e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:12.334926+00:00
-- url     : https://prove2.me/theorems/4bebecaf-56da-5848-a561-79dae3b18a7d
-- title:
--   P2 M Formalism Indef R Fin U1 nat Cast mul apply  c4c34c158c7e: P2 M Formalism Indef R Fin U1 nat Cast mul apply  c4c34c158c7e
-- statement:
--   The P2 M Formalism Indef R Fin U1 nat Cast mul apply  c4c34c158c7e construction uses the P2 M Formalism Indef R Fin U1 nat Cast mul apply  c4c34c158c7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L38-L41

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem P2M_Formalism_IndefR_Fin_U1_natCast_mul_apply__c4c34c158c7e (N : ℕ) (z : Af F) (v : HeightOneSpectrum (𝓞 F)) :
    ((N : Af F) * z) v = (N : v.adicCompletion F) * z v := by sorry

alias «Formalism».«IndefR».«Fin».«U1».«natCast_mul_apply'» := P2M_Formalism_IndefR_Fin_U1_natCast_mul_apply__c4c34c158c7e
