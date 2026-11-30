-- Prove2me | Theorems.hex_6f.hex_29.Thm_Formalism_L2_SG_PoincareInHH_Cut_pser_Re
-- name    : Formalism.L2.SG.PoincareInHH.Cut.pser_Re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:42:50.095883+00:00
-- url     : https://prove2.me/theorems/6f296ee2-95ad-42a1-8938-b6fb2f178847
-- title:
--   Cut: pser Re
-- statement:
--   The Cut construction uses the pser Re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHCut.lean#L381-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHCut.lean#L381-L403

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.pser_Re (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (hKL : X.LevelSubgroupNormalized) (hKM : MeasurableSet X.K2)
    (T : Cu X u hK) (Dt : Set X.B.I.GA) (y : X.B.I.GA) :
    ∫ g, X.B.e g * Pser X u hK Dt T (y * (1, g)) ∂X.B.μf = Pser X u hK Dt T y := by sorry
