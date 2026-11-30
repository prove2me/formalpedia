-- Prove2me | Theorems.hex_49.hex_3d.Thm_Formalism_MainNotions_S_Pv_Mom_map_muS_cjM
-- name    : Formalism.MainNotions.S.Pv.Mom.map_muS_cjM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:43:45.797679+00:00
-- url     : https://prove2.me/theorems/493d92ac-5ae4-53fd-82e5-bc083b1ef69f
-- title:
--   Mom: map mu S cj M
-- statement:
--   The Mom construction uses the map mu S cj M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTwMeas.lean#L221-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTwMeas.lean#L221-L254

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.Mom.map_muS_cjM {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)} (κN : ENNReal)
    (hW : IsHaarOn (UWset k r z) μW) :
    (muS μW (haarLie (Nset k r) κN)).map (fun x => fun i j => (twT k r * Matrix.of x * (twT k r)⁻¹) i j) =
      muS μW (haarLie (Nset k r) κN) := by sorry
