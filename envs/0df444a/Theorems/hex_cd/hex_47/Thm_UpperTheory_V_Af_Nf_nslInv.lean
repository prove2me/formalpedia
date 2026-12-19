-- Prove2me | Theorems.hex_cd.hex_47.Thm_UpperTheory_V_Af_Nf_nslInv
-- name    : UpperTheory.V.Af.Nf.nslInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:10:13.72425+00:00
-- url     : https://prove2.me/theorems/cd47c984-71ad-585b-99f0-57b01bcc457d
-- title:
--   Nf: nsl Inv
-- statement:
--   The Nf construction uses the nsl Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/NslInv.lean#L49-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/NslInv.lean#L49-L67

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslMul
import Definitions.hex_04.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslMdiffPos
import Definitions.hex_ab.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_NslInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm

theorem UpperTheory.V.Af.Nf.nslInv :
    UpperTheory.V.Af.Nf.NslInv := by sorry
