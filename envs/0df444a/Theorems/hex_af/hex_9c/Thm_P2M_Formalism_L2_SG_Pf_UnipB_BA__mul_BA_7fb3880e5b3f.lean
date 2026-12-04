-- Prove2me | Theorems.hex_af.hex_9c.Thm_P2M_Formalism_L2_SG_Pf_UnipB_BA__mul_BA_7fb3880e5b3f
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_BA__mul_BA_7fb3880e5b3f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:45:54.558173+00:00
-- url     : https://prove2.me/theorems/af9c33bc-76e2-52f9-a3f1-61ce7fb6c884
-- title:
--   P2 M Formalism L2 SG Pf Unip B BA  mul BA 7fb3880e5b3f: P2 M Formalism L2 SG Pf Unip B BA  mul BA 7fb3880e5b3f
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B BA  mul BA 7fb3880e5b3f construction uses the P2 M Formalism L2 SG Pf Unip B BA  mul BA 7fb3880e5b3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/PrincipalCongruenceMemLevel.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/PrincipalCongruenceMemLevel.lean#L29-L30

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_UnipB_BA__mul_BA_7fb3880e5b3f : BA' X * BA X = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«BA'_mul_BA» := P2M_Formalism_L2_SG_Pf_UnipB_BA__mul_BA_7fb3880e5b3f
