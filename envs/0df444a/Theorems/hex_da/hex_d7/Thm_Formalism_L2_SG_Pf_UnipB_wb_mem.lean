-- Prove2me | Theorems.hex_da.hex_d7.Thm_Formalism_L2_SG_Pf_UnipB_wb_mem
-- name    : Formalism.L2.SG.Pf.UnipB.wb_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:14:46.163146+00:00
-- url     : https://prove2.me/theorems/dad7a1f7-6336-513a-af2a-44c81195c909
-- title:
--   Unip B: wb mem
-- statement:
--   The Unip B construction uses the wb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L190-L194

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

theorem Formalism.L2.SG.Pf.UnipB.wb_mem (i : Fin (mW X)) (a : Fin D.R.rS) :
    hE X (X.eR a) ((wb X i : Wsub X) : Fin X.B.I.n → X.B.I.E) = 0 ∧
      hE X (X.fR a) ((wb X i : Wsub X) : Fin X.B.I.n → X.B.I.E) = 0 := by sorry
