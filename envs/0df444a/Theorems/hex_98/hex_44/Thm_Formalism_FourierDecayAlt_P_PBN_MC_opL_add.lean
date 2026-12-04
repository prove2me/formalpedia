-- Prove2me | Theorems.hex_98.hex_44.Thm_Formalism_FourierDecayAlt_P_PBN_MC_opL_add
-- name    : Formalism.FourierDecayAlt.P.PBN.MC.opL_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:09:14.9378+00:00
-- url     : https://prove2.me/theorems/98449653-6c30-5f88-882e-3a1742f002ae
-- title:
--   MC: op L add
-- statement:
--   The MC construction uses the op L add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResGContDiffAt.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResGContDiffAt.lean#L96-L98

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem Formalism.FourierDecayAlt.P.PBN.MC.opL_add (l : Fin r) (i : Fin 6) {f g : (Fin r → ℂ) → V} (hf : f ∈ WSm r V) (hg : g ∈ WSm r V) :
    opL l i (f + g) = opL l i f + opL l i g := by sorry
