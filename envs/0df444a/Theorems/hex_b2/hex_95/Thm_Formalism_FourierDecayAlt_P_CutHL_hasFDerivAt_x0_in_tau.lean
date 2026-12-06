-- Prove2me | Theorems.hex_b2.hex_95.Thm_Formalism_FourierDecayAlt_P_CutHL_hasFDerivAt_x0_in_tau
-- name    : Formalism.FourierDecayAlt.P.CutHL.hasFDerivAt_x0_in_tau
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:44.13311+00:00
-- url     : https://prove2.me/theorems/b29537d2-9f04-5b15-961a-86b726cb7a90
-- title:
--   Cut HL: has FDeriv At x0 in tau
-- statement:
--   The Cut HL construction uses the has FDeriv At x0 in tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L117-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L117-L141

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.hasFDerivAt_x0_in_tau (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (s : ℂ) :
    ∃ L : ℂ →L[ℝ] B.Mat k r, HasFDerivAt (fun τ' : ℂ => x0 k r j hj Z τ' γ) L τ ∧
      L (s * τ) = x0 k r j hj Z τ γ * hM k r j hj (Fin.last j) (Fin.last j) s := by sorry
