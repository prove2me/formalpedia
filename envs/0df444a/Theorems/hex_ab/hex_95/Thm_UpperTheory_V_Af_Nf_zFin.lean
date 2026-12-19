-- Prove2me | Theorems.hex_ab.hex_95.Thm_UpperTheory_V_Af_Nf_zFin
-- name    : UpperTheory.V.Af.Nf.zFin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:48:20.217334+00:00
-- url     : https://prove2.me/theorems/ab95642e-00cc-5682-844b-6b9ae412e937
-- title:
--   Nf: z Fin
-- statement:
--   The Nf construction uses the z Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/InfGLScalar.lean#L66-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/InfGLScalar.lean#L66-L94

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_26.hex_47.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuantumMinorsCasimir
import Definitions.hex_3e.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_InfGLScalar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.TR Matrix

theorem UpperTheory.V.Af.Nf.zFin :
    UpperTheory.V.Af.Nf.ZFin := by sorry
