-- Prove2me | Theorems.hex_d8.hex_44.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_A1_mem_ext
-- name    : Formalism.FourierDecayAlt.P.RecursionWithDensities.A1.mem_ext
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:37:36.937613+00:00
-- url     : https://prove2.me/theorems/d844bdc9-2cb5-42c8-ad33-0551b79e2fab
-- title:
--   A1: mem ext
-- statement:
--   The A1 construction uses the mem ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RecursionWithDensities.lean#L172-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RecursionWithDensities.lean#L172-L191

import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_7e.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequalitySplitBySize
import Definitions.hex_2f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AntidiagMulDiagonal
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RecursionWithDensities Formalism.FourierDecayAlt.P.RecursionWithDensities.A1
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TA Finset
open scoped ComplexConjugate InnerProductSpace
open Classical
variable {E : Type} [Field E] [DecidableEq E]

theorem Formalism.FourierDecayAlt.P.RecursionWithDensities.A1.mem_ext (Sg : ℕ → ℕ → Finset E) (i s : ℕ) (hs : 1 ≤ s) (hsi : s ≤ i) (h : Pt E) (t : E) :
    TA.ext h s t ∈ PT Sg i ↔ h ∈ PT Sg (i - s) ∧ t ∈ Sg i s := by sorry
