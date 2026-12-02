-- Prove2me | Theorems.hex_9b.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBH_tL_iota
-- name    : Formalism.FourierDecayAlt.P.PBH.tL_iota
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:07:20.813881+00:00
-- url     : https://prove2.me/theorems/9bd9ddb2-d39f-5992-8efc-898e69cd5a31
-- title:
--   PBH: t L iota
-- statement:
--   The PBH construction uses the t L iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L155-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L155-L170

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBH.tL_iota {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * ρ + k + 1) → ℂ}
    (hz : inWb k ρ z) (hz' : inWb k ρ z') (Y : ℂ) (a b : Fin 2) (f : Mx k (1 + ρ) → E) {g : Mx k ρ}
    (hg : g ∈ Glev k ρ (Fin.last ρ)) :
    tL k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') (Fin.last (1 + ρ)) Y a b f (ιLev k 1 ρ g) =
      tL k ρ z z' (Fin.last ρ) Y a b (fun x => f (ιLev k 1 ρ x)) g := by sorry
