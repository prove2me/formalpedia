-- Prove2me | Theorems.hex_d8.hex_66.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_top_pull
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.top_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:17:04.298314+00:00
-- url     : https://prove2.me/theorems/d866f7d7-2502-5073-a100-51f0c1560207
-- title:
--   Wirtinger Operators: top pull
-- statement:
--   The Wirtinger Operators construction uses the top pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L63-L68

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.top_pull (hC : CurveLevi) (hH : HpartLevi) (u : ℂ) (p q : Fin (2 * r + k + 1)) (hpq : Good k r j p q)
    (f : Q.Mx k r → E) (Z : MJ j) :
    QuantumDeterminants.Top (EabH (Hpk k r)) u p q f (x0 k r j hj Z τ γ) =
      TopG (EopZ k r j) u p q (fun Z' => f (x0 k r j hj Z' τ γ)) Z := by sorry
