-- Prove2me | Theorems.hex_c3.hex_26.Thm_Formalism_FourierDecayAlt_P_PBE_ccle_castF
-- name    : Formalism.FourierDecayAlt.P.PBE.ccle_castF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:04:33.935562+00:00
-- url     : https://prove2.me/theorems/c32682d3-d97d-5a35-affd-118bf3488e8d
-- title:
--   PBE: ccle cast F
-- statement:
--   The PBE construction uses the ccle cast F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplySub.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplySub.lean#L33-L38

import Definitions.hex_51.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBE.ccle_castF {a b : ℕ} (e : a = b) {A : ℝ} {m : ℕ} {F : B.Mat k b → E} {c : ℝ} (h : B.CCle A m F c) :
    B.CCle A m (D.castF e F) c := by sorry
