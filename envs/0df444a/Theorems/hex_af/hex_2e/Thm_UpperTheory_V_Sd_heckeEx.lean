-- Prove2me | Theorems.hex_af.hex_2e.Thm_UpperTheory_V_Sd_heckeEx
-- name    : UpperTheory.V.Sd.heckeEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:19.37565+00:00
-- url     : https://prove2.me/theorems/af2efb51-f3b1-5f6b-b0e6-c73e5d4c2199
-- title:
--   Sd: hecke Ex
-- statement:
--   The Sd construction uses the hecke Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/HeckeEx.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/HeckeEx.lean#L189-L191

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_85.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformModel
import Definitions.hex_53.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TwoNeZeroNat
import Definitions.hex_ba.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HeckeEx
import Theorems.hex_86.hex_ac.Thm_UpperTheory_Reformulated_B_hecke_existence_heckeEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CongruenceSubgroup UpperHalfPlane ModularForm UpperTheory.V.Af
open scoped MatrixGroups ModularForm Manifold

theorem UpperTheory.V.Sd.heckeEx :
    UpperTheory.V.Sd.HeckeEx := by sorry
