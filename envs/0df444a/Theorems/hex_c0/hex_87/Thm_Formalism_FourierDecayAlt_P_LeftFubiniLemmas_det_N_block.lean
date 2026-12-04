-- Prove2me | Theorems.hex_c0.hex_87.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_det_N_block
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.det_N_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:39.386715+00:00
-- url     : https://prove2.me/theorems/c08755cc-d8f7-569a-a49c-3eff84b36b62
-- title:
--   Left Fubini Lemmas: det N block
-- statement:
--   The Left Fubini Lemmas construction uses the det N block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L160-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L160-L169

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p m : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.det_N_block (nn : B.Mat k (p + m)) (hn : nn ∈ Nset k (p + m)) :
    (Matrix.of (fun c b : Fin p => nn ⟨c.val, by omega⟩ ⟨b.val, by omega⟩)).det = 1 := by sorry
