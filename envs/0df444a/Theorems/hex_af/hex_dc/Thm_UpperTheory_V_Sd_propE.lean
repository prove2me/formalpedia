-- Prove2me | Theorems.hex_af.hex_dc.Thm_UpperTheory_V_Sd_propE
-- name    : UpperTheory.V.Sd.propE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:07.558597+00:00
-- url     : https://prove2.me/theorems/afdc87df-72e0-5f4b-91af-49ae02f68c39
-- title:
--   Sd: prop E
-- statement:
--   The Sd construction uses the prop E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SumDivHecke.lean#L153-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SumDivHecke.lean#L153-L245

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UnitForm
import Definitions.hex_33.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisChi
import Definitions.hex_70.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ConstSmall
import Definitions.hex_3c.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_CuspOf
import Definitions.hex_d1.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EigLift
import Definitions.hex_01.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EPrim
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SumDivHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af
open scoped MatrixGroups ModularForm

theorem UpperTheory.V.Sd.propE :
    UpperTheory.V.Sd.PropE := by sorry
