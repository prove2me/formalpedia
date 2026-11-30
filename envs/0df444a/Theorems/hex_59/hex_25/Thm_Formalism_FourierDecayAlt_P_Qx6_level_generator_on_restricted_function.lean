-- Prove2me | Theorems.hex_59.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_on_restricted_function
-- name    : Formalism.FourierDecayAlt.P.Qx6.level_generator_on_restricted_function
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:54:14.224474+00:00
-- url     : https://prove2.me/theorems/59259b85-6375-524c-9f57-a40d92fc74b0
-- title:
--   Qx6: level generator on restricted function
-- statement:
--   The Qx6 construction uses the level generator on restricted function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1396-L1402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1396-L1402

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.level_generator_on_restricted_function (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J)
    (a b : Fin (mdim k r l.castSucc)) {g : Mx k r} (hg : g ∈ Glev k r l.castSucc ∩ D) :
    ((E0 E l.castSucc hD a b (J0 hD hJ) : (levData E l.castSucc hD).V) : Mx k r → E) g =
      EH k r (posL k r l.castSucc a) (posL k r l.castSucc b) J g := by sorry
