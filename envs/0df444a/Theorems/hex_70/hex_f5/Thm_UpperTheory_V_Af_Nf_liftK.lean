-- Prove2me | Theorems.hex_70.hex_f5.Thm_UpperTheory_V_Af_Nf_liftK
-- name    : UpperTheory.V.Af.Nf.liftK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:52:23.938459+00:00
-- url     : https://prove2.me/theorems/70f5c0cc-54a5-500c-9871-e819893d64ad
-- title:
--   Nf: lift K
-- statement:
--   The Nf construction uses the lift K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/OrthCases.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/OrthCases.lean#L58-L92

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_b0.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_Decomp
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslMul
import Definitions.hex_7d.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_OrthCases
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
open NumberField Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Sd
open scoped Matrix MatrixGroups
open UpperTheory.V.Af.Nf

theorem UpperTheory.V.Af.Nf.liftK :
    UpperTheory.V.Af.Nf.LiftK := by sorry
