-- Prove2me | Theorems.hex_9a.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_NL_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.NL_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:30.126501+00:00
-- url     : https://prove2.me/theorems/9ac5d23e-0208-5dc4-9ddd-c11a02ddfbd8
-- title:
--   Capelli Expansion Lemmas: NL left
-- statement:
--   The Capelli Expansion Lemmas construction uses the NL left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L49-L57

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.NL_left (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (l : Fin (r + 1)) (u : ℂ) (i : Fin (r + 1))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (f : Mx k r → E) :
    NL k r z z' l u (fun x => f (wCell k r i c * x)) = fun x => NL k r z z' l u f (wCell k r i c * x) := by sorry
