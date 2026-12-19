-- Prove2me | Theorems.hex_51.hex_3f.Thm_UpperTheory_V_Af_Nf_liftExp
-- name    : UpperTheory.V.Af.Nf.liftExp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:40:05.52059+00:00
-- url     : https://prove2.me/theorems/513f34c3-64a1-5cdc-bbe9-cee307f73333
-- title:
--   Nf: lift Exp
-- statement:
--   The Nf construction uses the lift Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/LiftExp.lean#L56-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/LiftExp.lean#L56-L102

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_cb.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_IntOfIntegers
import Definitions.hex_5d.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_KOpen
import Definitions.hex_f9.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CoefAt
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_AbsF
import Definitions.hex_e1.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_LiftExp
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual
open GlobalTheory.CuspRep UpperTheory.V.Sd CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm
open UpperTheory.V.Af UpperTheory.V.Af.Nf

theorem UpperTheory.V.Af.Nf.liftExp :
    UpperTheory.V.Af.Nf.LiftExp := by sorry
