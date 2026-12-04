-- Prove2me | Theorems.hex_94.hex_9e.Thm_Formalism_FourierDecayAlt_P_PBQ_nL_eq
-- name    : Formalism.FourierDecayAlt.P.PBQ.nL_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:07.287392+00:00
-- url     : https://prove2.me/theorems/949e3dfc-8ca8-50b2-87ca-74bfddd266f4
-- title:
--   PBQ: n L eq
-- statement:
--   The PBQ construction uses the n L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L128-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L128-L171

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.nL_eq {j ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin j → ℂ) :
    LevelPointCoordinates.nL k (j + ρ) j (by omega) a = U.Rn k j ρ (cL a, 0) := by sorry
