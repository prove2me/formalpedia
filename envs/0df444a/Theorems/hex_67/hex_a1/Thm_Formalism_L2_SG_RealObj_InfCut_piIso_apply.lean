-- Prove2me | Theorems.hex_67.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_apply
-- name    : Formalism.L2.SG.RealObj.InfCut.piIso_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:02:25.741039+00:00
-- url     : https://prove2.me/theorems/67a150c2-7180-5528-bb8f-a0fa4f4769a2
-- title:
--   Inf Cut: pi Iso apply
-- statement:
--   The Inf Cut construction uses the pi Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L200-L201

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.RealObj.InfCut.piIso_apply (u : D.what₂.Word) (s : X.B.I.Ginf) (hs : s ∈ X.SinfU u) (x : X.Vpi u) :
    piIso X u s hs x = X.piU u s x := by sorry
