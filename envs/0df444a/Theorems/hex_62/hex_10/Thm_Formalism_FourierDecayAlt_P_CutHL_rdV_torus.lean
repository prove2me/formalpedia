-- Prove2me | Theorems.hex_62.hex_10.Thm_Formalism_FourierDecayAlt_P_CutHL_rdV_torus
-- name    : Formalism.FourierDecayAlt.P.CutHL.rdV_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:10:07.541404+00:00
-- url     : https://prove2.me/theorems/62109a19-8a13-5b30-b8c3-7285db7aaaa5
-- title:
--   Cut HL: rd V torus
-- statement:
--   The Cut HL construction uses the rd V torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L143-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L143-L162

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

theorem Formalism.FourierDecayAlt.P.CutHL.rdV_torus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (hj : j + 1 ≤ r) (Dm : Set (Q.Mx k r))
    (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
    (hS : Q.SmoothLev k r 0 Dm Ψ) (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1)))
    (hx : x0 k r j hj Z τ γ ∈ Dm) (s : ℂ) :
    RdV (hM k r j hj (Fin.last j) (Fin.last j) s) Ψ (x0 k r j hj Z τ γ) =
      fderiv ℝ (fun τ' => Ψ (x0 k r j hj Z τ' γ)) τ (s * τ) := by sorry
