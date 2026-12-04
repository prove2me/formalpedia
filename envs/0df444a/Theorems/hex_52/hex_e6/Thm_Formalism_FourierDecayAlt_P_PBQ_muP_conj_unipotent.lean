-- Prove2me | Theorems.hex_52.hex_e6.Thm_Formalism_FourierDecayAlt_P_PBQ_muP_conj_unipotent
-- name    : Formalism.FourierDecayAlt.P.PBQ.muP_conj_unipotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:39.67153+00:00
-- url     : https://prove2.me/theorems/52e6caba-3755-5124-84e6-562ae303503a
-- title:
--   PBQ: mu P conj unipotent
-- statement:
--   The PBQ construction uses the mu P conj unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GNConjTranspose.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GNConjTranspose.lean#L21-L35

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

theorem Formalism.FourierDecayAlt.P.PBQ.muP_conj_unipotent (q : Matrix (Fin p) (Fin p) ℂ) (hq : IsUnit q.det) (a : Matrix (Fin p) (Fin (2 * ρ + k + 1)) ℂ)
    (b : Matrix (Fin p) (Fin p) ℂ) (c : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) :
    U.muP k p ρ q * U.blk3 1 a b 0 1 c 0 0 1 * U.muP k p ρ q⁻¹ =
      U.blk3 1 (q * a) (q * b * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p)) 0 1 (c * (G.wMat p * (q⁻¹)ᴴ⁻¹ * G.wMat p)) 0 0 1 := by sorry
