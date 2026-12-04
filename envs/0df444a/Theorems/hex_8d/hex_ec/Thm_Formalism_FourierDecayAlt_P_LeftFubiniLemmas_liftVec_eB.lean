-- Prove2me | Theorems.hex_8d.hex_ec.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_liftVec_eB
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.liftVec_eB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:36:57.733585+00:00
-- url     : https://prove2.me/theorems/8decc0a6-60f7-51a5-bfc0-6b7ac121c623
-- title:
--   Left Fubini Lemmas: lift Vec e B
-- statement:
--   The Left Fubini Lemmas construction uses the lift Vec e B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L16-L41

import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Theorems.hex_b7.hex_83.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_eB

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.liftVec_eB (u : Fin (2 * ρ + k + 1) → ℂ) (x : U.Ix k p ρ) :
    liftVec k p ρ u (U.eB k p ρ x) = Sum.elim (Sum.elim (fun _ => 0) u) (fun _ => 0) x := by sorry
