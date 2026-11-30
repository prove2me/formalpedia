-- Prove2me | Theorems.hex_73.hex_8d.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_dp0
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.dp0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T20:36:32.106677+00:00
-- url     : https://prove2.me/theorems/738d3594-32cf-4d52-9b3d-975a1371c11c
-- title:
--   Sign Antidiagonal: dp0
-- statement:
--   The Sign Antidiagonal construction uses the dp0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightDerivativeRulePsi.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightDerivativeRulePsi.lean#L48-L49

import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} (z' : Fin (2 * r + k + 1) → ℂ) (p q : Fin (2 * r + k + 1))

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.dp0 (hp : p.val < r) (hq : r + k < q.val) : dpsiP k r z' p q = 0 := by sorry
