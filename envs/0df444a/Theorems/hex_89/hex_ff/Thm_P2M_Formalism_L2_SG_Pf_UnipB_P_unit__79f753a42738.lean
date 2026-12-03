-- Prove2me | Theorems.hex_89.hex_ff.Thm_P2M_Formalism_L2_SG_Pf_UnipB_P_unit__79f753a42738
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_P_unit__79f753a42738
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:22.78246+00:00
-- url     : https://prove2.me/theorems/89ff2474-59a7-55bf-aea0-0494e44f4fa5
-- title:
--   P2 M Formalism L2 SG Pf Unip B P unit  79f753a42738: P2 M Formalism L2 SG Pf Unip B P unit  79f753a42738
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B P unit  79f753a42738 construction uses the P2 M Formalism L2 SG Pf Unip B P unit  79f753a42738 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L387-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L387-L387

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
variable (v : InfinitePlace X.B.I.F)

theorem P2M_Formalism_L2_SG_Pf_UnipB_P_unit__79f753a42738 : IsUnit (X.B.I.P v).det := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«P_unit'» := P2M_Formalism_L2_SG_Pf_UnipB_P_unit__79f753a42738
