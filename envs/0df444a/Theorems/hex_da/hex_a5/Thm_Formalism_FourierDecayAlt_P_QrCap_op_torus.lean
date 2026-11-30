-- Prove2me | Theorems.hex_da.hex_a5.Thm_Formalism_FourierDecayAlt_P_QrCap_op_torus
-- name    : Formalism.FourierDecayAlt.P.QrCap.op_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:44.22225+00:00
-- url     : https://prove2.me/theorems/daa5eab6-0a34-57f3-b24f-64c5ee935619
-- title:
--   Qr Cap: op torus
-- statement:
--   The Qr Cap construction uses the op torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowKAllPos.lean#L94-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowKAllPos.lean#L94-L121

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}

theorem Formalism.FourierDecayAlt.P.QrCap.op_torus (hR : IsRepW k r z π) {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hB : IsFrameOf k r [z] Bs)
    (θ : Fin k → ℝ) :
    π (NormedSpace.exp (∑ c, ((θ c : ℂ) * Complex.I) • unitB (Hpk k r) Bs c c)) =
      NormedSpace.exp (∑ c, ((θ c : ℂ) * Complex.I) • ecOp π (unitB (Hpk k r) Bs c c)) := by sorry
