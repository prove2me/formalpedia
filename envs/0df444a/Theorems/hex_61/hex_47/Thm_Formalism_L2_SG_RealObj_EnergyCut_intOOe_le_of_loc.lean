-- Prove2me | Theorems.hex_61.hex_47.Thm_Formalism_L2_SG_RealObj_EnergyCut_intOOe_le_of_loc
-- name    : Formalism.L2.SG.RealObj.EnergyCut.intOOe_le_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:36:43.956615+00:00
-- url     : https://prove2.me/theorems/61479792-41ca-55c5-ba9e-420584fc589a
-- title:
--   Energy Cut: int OOe le of loc
-- statement:
--   The Energy Cut construction uses the int OOe le of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyCut.lean#L162-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyCut.lean#L162-L212

import Mathlib
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.RealObj.EnergyCut.intOOe_le_of_loc (u u' : D.what₂.Word) (sc : ℝ) (hd : ∀ v, 0 < X.dv v) (h : LocEnergy X u u' sc) :
    intOOe X u u' sc ≤ ENNReal.ofReal (1 / degX X) := by sorry
