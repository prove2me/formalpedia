-- Prove2me | Theorems.hex_9e.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBH_lowV_lift
-- name    : Formalism.FourierDecayAlt.P.PBH.lowV_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:11:29.245159+00:00
-- url     : https://prove2.me/theorems/9ec13bb5-0d63-5af1-aa51-2fa744c13fde
-- title:
--   PBH: low V lift
-- statement:
--   The PBH construction uses the low V lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowVLift.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowVLift.lean#L18-L22

import Definitions.hex_ef.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeMemOfHaar
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.lowV_lift (ρ : ℕ) (v : Fin (2 * ρ + k + 1) → ℂ) : U.lowV k 1 ρ (liftVec k 1 ρ v) = v := by sorry
