-- Prove2me | Theorems.hex_a4.hex_54.Thm_UpperTheory_V_Af_Nf_classCT
-- name    : UpperTheory.V.Af.Nf.classCT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:43:07.025665+00:00
-- url     : https://prove2.me/theorems/a4544d09-04a3-5bc8-88f6-b182212efcbb
-- title:
--   Nf: class CT
-- statement:
--   The Nf construction uses the class CT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/ClassCT.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/ClassCT.lean#L73-L89

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslMul
import Definitions.hex_04.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslMdiffPos
import Definitions.hex_3f.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_ClassCT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CongruenceSubgroup UpperTheory.V.Af.Nf
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm Pointwise

theorem UpperTheory.V.Af.Nf.classCT :
    UpperTheory.V.Af.Nf.ClassCT := by sorry
