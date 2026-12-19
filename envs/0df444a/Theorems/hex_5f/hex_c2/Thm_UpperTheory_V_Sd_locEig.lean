-- Prove2me | Theorems.hex_5f.hex_c2.Thm_UpperTheory_V_Sd_locEig
-- name    : UpperTheory.V.Sd.locEig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:49:12.883703+00:00
-- url     : https://prove2.me/theorems/5fc22369-090b-5c80-8a10-67f11ce79c31
-- title:
--   Sd: loc Eig
-- statement:
--   The Sd construction uses the loc Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LocEig.lean#L244-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LocEig.lean#L244-L319

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_ee.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LocEig
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Sd

theorem UpperTheory.V.Sd.locEig : UpperTheory.V.Sd.LocEig := by sorry
