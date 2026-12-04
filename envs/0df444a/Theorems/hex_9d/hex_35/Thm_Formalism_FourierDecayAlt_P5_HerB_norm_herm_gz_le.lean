-- Prove2me | Theorems.hex_9d.hex_35.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_herm_gz_le
-- name    : Formalism.FourierDecayAlt.P5.HerB.norm_herm_gz_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:00:19.976841+00:00
-- url     : https://prove2.me/theorems/9d35666a-082e-55dc-9e86-40374fb270fe
-- title:
--   Her B: norm herm gz le
-- statement:
--   The Her B construction uses the norm herm gz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L283-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L283-L301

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
variable (z z' : Fin (2 * r + k + 1) → ℂ)

theorem Formalism.FourierDecayAlt.P5.HerB.norm_herm_gz_le (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z)
    {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r)) (R : ℝ) (hR : ‖zetaL k r z z' (Fin.last r) g‖ ≤ R)
    (p : Fin (2 * r + k + 1)) (hp : r ≤ p.val ∧ p.val ≤ r + k) :
    ‖herm (Hpk k r) (bvec p) (g *ᵥ z')‖ ≤ bz z z' p R := by sorry
