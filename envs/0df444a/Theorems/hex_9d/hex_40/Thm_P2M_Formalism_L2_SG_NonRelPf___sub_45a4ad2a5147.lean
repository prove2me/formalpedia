-- Prove2me | Theorems.hex_9d.hex_40.Thm_P2M_Formalism_L2_SG_NonRelPf___sub_45a4ad2a5147
-- name    : P2M_Formalism_L2_SG_NonRelPf___sub_45a4ad2a5147
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:15:16.92275+00:00
-- url     : https://prove2.me/theorems/9d40f2d7-15c9-553a-a672-e6aab05334b4
-- title:
--   P2 M Formalism L2 SG Non Rel Pf   sub 45a4ad2a5147: P2 M Formalism L2 SG Non Rel Pf   sub 45a4ad2a5147
-- statement:
--   The P2 M Formalism L2 SG Non Rel Pf   sub 45a4ad2a5147 construction uses the P2 M Formalism L2 SG Non Rel Pf   sub 45a4ad2a5147 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L92-L93

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_NonRelPf___sub_45a4ad2a5147 (X : HidaSetting D) (v) (a b : D.host.E) : Φ X v (a - b) = Φ X v a - Φ X v b := by sorry

alias «Formalism».«L2».«SG».«NonRelPf».«Φ_sub» := P2M_Formalism_L2_SG_NonRelPf___sub_45a4ad2a5147
