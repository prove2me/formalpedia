-- Prove2me | Theorems.hex_79.hex_b4.Thm_P2M_Formalism_IndefR_Fin_U1_natCast_apply__ccd2266095f4
-- name    : P2M_Formalism_IndefR_Fin_U1_natCast_apply__ccd2266095f4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:14.11513+00:00
-- url     : https://prove2.me/theorems/79b41f61-bc98-5965-affb-34dc0bed7dc5
-- title:
--   P2 M Formalism Indef R Fin U1 nat Cast apply  ccd2266095f4: P2 M Formalism Indef R Fin U1 nat Cast apply  ccd2266095f4
-- statement:
--   The P2 M Formalism Indef R Fin U1 nat Cast apply  ccd2266095f4 construction uses the P2 M Formalism Indef R Fin U1 nat Cast apply  ccd2266095f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L33-L36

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

theorem P2M_Formalism_IndefR_Fin_U1_natCast_apply__ccd2266095f4 (N : ℕ) (v : HeightOneSpectrum (𝓞 F)) : (N : Af F) v = (N : v.adicCompletion F) := by sorry

alias «Formalism».«IndefR».«Fin».«U1».«natCast_apply'» := P2M_Formalism_IndefR_Fin_U1_natCast_apply__ccd2266095f4
