-- Prove2me | Theorems.hex_63.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBQ_embG_uni_mid
-- name    : Formalism.FourierDecayAlt.P.PBQ.embG_uni_mid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:57:27.465374+00:00
-- url     : https://prove2.me/theorems/63d96b66-53cb-5633-9753-dc408a40c4b7
-- title:
--   PBQ: emb G uni mid
-- statement:
--   The PBQ construction uses the emb G uni mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GNConjTranspose.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GNConjTranspose.lean#L78-L84

import Definitions.hex_a2.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixBlockThreeMul
import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.embG_uni_mid (ν : B.Mat k ρ) (a : Matrix (Fin p) (Fin (2 * ρ + k + 1)) ℂ) (b : Matrix (Fin p) (Fin p) ℂ)
    (c : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) (i j : Fin (2 * ρ + k + 1)) :
    (U.embG k p ρ ν * U.blk3 1 a b 0 1 c 0 0 1) (U.eB k p ρ (Sum.inl (Sum.inr i))) (U.eB k p ρ (Sum.inl (Sum.inr j))) =
      ν i j := by sorry
