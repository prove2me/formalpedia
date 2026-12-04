-- Prove2me | Theorems.hex_9a.hex_b9.Thm_Formalism_L2_SG_RowsAbsX_sign_list_injective
-- name    : Formalism.L2.SG.RowsAbsX.sign_list_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:12.030376+00:00
-- url     : https://prove2.me/theorems/9ab90b8a-b9c1-5821-9634-246923c5fc97
-- title:
--   Rows Abs X: sign list injective
-- statement:
--   The Rows Abs X construction uses the sign list injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsX.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsX.lean#L41-L50

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RowsAbsX.sign_list_injective {K : Type} [Ring K] (r : ℕ) :
    ∀ (b : ℕ) (x y : TB.Pt K), DataInst.signAux r b x = DataInst.signAux r b y → x = y
  := by sorry
