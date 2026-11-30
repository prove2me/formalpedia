-- Prove2me | Theorems.hex_49.hex_78.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_herm_le
-- name    : Formalism.FourierDecayAlt.P5.HerB.norm_herm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:08.625203+00:00
-- url     : https://prove2.me/theorems/497897fe-9c59-56a2-b556-3f14a7755f83
-- title:
--   Her B: norm herm le
-- statement:
--   The Her B construction uses the norm herm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L137-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L137-L195

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P5.HerB.norm_herm_le {a b c : Fin (2 * r + k + 1) → ℂ} (ha : inWb k r a) (hb : inWb k r b) (hc : inWb k r c)
    (hbn : (herm (Hpk k r) b b).re < 0) :
    ‖herm (Hpk k r) a c‖ ≤ (herm (Hpk k r) a a).re + (herm (Hpk k r) c c).re +
      (-(herm (Hpk k r) b b).re)⁻¹ * (‖herm (Hpk k r) a b‖ ^ 2 + ‖herm (Hpk k r) c b‖ ^ 2 +
        ‖herm (Hpk k r) a b‖ * ‖herm (Hpk k r) c b‖) := by sorry
