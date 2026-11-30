-- Prove2me | Theorems.hex_a2.hex_20.Thm_UpperTheory_V_HV_sumOut
-- name    : UpperTheory.V.HV.sumOut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:34.259278+00:00
-- url     : https://prove2.me/theorems/a2208d11-777c-563e-87c9-d7fa85979eae
-- title:
--   HV: sum Out
-- statement:
--   The HV construction uses the sum Out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/SumOut.lean#L50-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/SumOut.lean#L50-L231

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_RedPrime
import Definitions.hex_b5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Cases
import Definitions.hex_4f.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CardLeLevel
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostLevel
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
import Definitions.hex_2c.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SumOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
set_option maxHeartbeats 400000

theorem UpperTheory.V.HV.sumOut :
    CountI → CountZ → CountII → CountIII → SumOut := by sorry
