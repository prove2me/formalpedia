-- Prove2me | Theorems.hex_9b.hex_e3.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__eq_inv_4320913ef577
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_JB__eq_inv_4320913ef577
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:17.907869+00:00
-- url     : https://prove2.me/theorems/9be3aee1-355f-5190-aa2d-098fa0641566
-- title:
--   P2 M Formalism L2 SG Pf Unip B JB  eq inv 4320913ef577: P2 M Formalism L2 SG Pf Unip B JB  eq inv 4320913ef577
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B JB  eq inv 4320913ef577 construction uses the P2 M Formalism L2 SG Pf Unip B JB  eq inv 4320913ef577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L306-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L306-L306

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_UnipB_JB__eq_inv_4320913ef577 : JB' X = (JB X)⁻¹ := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«JB'_eq_inv» := P2M_Formalism_L2_SG_Pf_UnipB_JB__eq_inv_4320913ef577
