-- Prove2me | Theorems.hex_60.hex_3f.Thm_UpperTheory_V_HV_sumIn
-- name    : UpperTheory.V.HV.sumIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:23:22.49715+00:00
-- url     : https://prove2.me/theorems/603f617c-e911-57a1-9d37-1a8ebb796975
-- title:
--   HV: sum In
-- statement:
--   The HV construction uses the sum In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/FinalLe.lean#L86-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/FinalLe.lean#L86-L263

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_2c.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_RedAll
import Definitions.hex_7a.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LossLe
import Definitions.hex_b5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Cases
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_4f.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CardLeLevel
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostLevel
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
import Definitions.hex_3d.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_FinalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.sumIn :
    CountII → CountV → CountVs → CountIV → SumIn := by sorry
