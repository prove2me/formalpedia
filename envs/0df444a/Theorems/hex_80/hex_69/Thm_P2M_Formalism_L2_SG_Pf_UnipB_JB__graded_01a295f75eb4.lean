-- Prove2me | Theorems.hex_80.hex_69.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:06.592895+00:00
-- url     : https://prove2.me/theorems/80691271-e8e6-5fb4-9bf5-600be7cb2f7a
-- title:
--   P2 M Formalism L2 SG Pf Unip B JB  graded 01a295f75eb4: P2 M Formalism L2 SG Pf Unip B JB  graded 01a295f75eb4
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B JB  graded 01a295f75eb4 construction uses the P2 M Formalism L2 SG Pf Unip B JB  graded 01a295f75eb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L308-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L308-L339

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

theorem P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4 : Graded (lvk X) (2 * D.R.rS + 2) (JB' X) := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«JB'_graded» := P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4
