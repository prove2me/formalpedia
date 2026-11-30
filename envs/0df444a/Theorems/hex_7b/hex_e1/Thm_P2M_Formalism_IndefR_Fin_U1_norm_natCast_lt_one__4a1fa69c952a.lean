-- Prove2me | Theorems.hex_7b.hex_e1.Thm_P2M_Formalism_IndefR_Fin_U1_norm_natCast_lt_one__4a1fa69c952a
-- name    : P2M_Formalism_IndefR_Fin_U1_norm_natCast_lt_one__4a1fa69c952a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:44.701843+00:00
-- url     : https://prove2.me/theorems/7be13550-f340-50ff-bcfe-f54314d7b3f6
-- title:
--   P2 M Formalism Indef R Fin U1 norm nat Cast lt one  4a1fa69c952a: P2 M Formalism Indef R Fin U1 norm nat Cast lt one  4a1fa69c952a
-- statement:
--   The P2 M Formalism Indef R Fin U1 norm nat Cast lt one  4a1fa69c952a construction uses the P2 M Formalism Indef R Fin U1 norm nat Cast lt one  4a1fa69c952a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L43-L57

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

theorem P2M_Formalism_IndefR_Fin_U1_norm_natCast_lt_one__4a1fa69c952a (v : HeightOneSpectrum (𝓞 F)) (c : ℕ) (hc : Ideal.absNorm v.asIdeal ∣ c) :
    ‖(c : v.adicCompletion F)‖ < 1 := by sorry

alias «Formalism».«IndefR».«Fin».«U1».«norm_natCast_lt_one'» := P2M_Formalism_IndefR_Fin_U1_norm_natCast_lt_one__4a1fa69c952a
