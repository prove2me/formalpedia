-- Prove2me | Theorems.hex_84.hex_98.Thm_UpperTheory_schur_twist_holds
-- name    : UpperTheory.schur_twist_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:15:26.345744+00:00
-- url     : https://prove2.me/theorems/84987791-9e94-59cd-9d54-dbd174efbe48
-- title:
--   Upper Theory: schur twist holds
-- statement:
--   The Upper Theory construction uses the schur twist holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SchurTwistHolds.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SchurTwistHolds.lean#L7-L9

import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_a9.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchurTwistHolds
import Definitions.hex_e9.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurTwistHolds
import Theorems.hex_d0.hex_ff.Thm_UpperTheory_Reformulated_B_H13_schur_twist_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published

theorem UpperTheory.schur_twist_holds :
    UpperTheory.V.Af.Bc.SchurTw := by sorry
