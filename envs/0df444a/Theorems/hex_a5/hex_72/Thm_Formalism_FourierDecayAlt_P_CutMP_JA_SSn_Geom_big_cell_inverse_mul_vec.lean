-- Prove2me | Theorems.hex_a5.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_big_cell_inverse_mul_vec
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.big_cell_inverse_mul_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:45:04.248824+00:00
-- url     : https://prove2.me/theorems/a572319a-d6ff-5c29-942e-ca01937a8af5
-- title:
--   Geom: big cell inverse mul vec
-- statement:
--   The Geom construction uses the big cell inverse mul vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L127-L130

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.big_cell_inverse_mul_vec {μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hc : ∀ a, c a ≠ 0) (hz : inWb k r z)
    (h : μᴴ * Hb k * μ = Hb k) : (bigCell k r c μ)⁻¹ *ᵥ z = wq k r z μ := by sorry
