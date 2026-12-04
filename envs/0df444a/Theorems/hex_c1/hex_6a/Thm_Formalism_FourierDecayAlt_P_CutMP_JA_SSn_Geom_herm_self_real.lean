-- Prove2me | Theorems.hex_c1.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_herm_self_real
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.herm_self_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:33:31.586665+00:00
-- url     : https://prove2.me/theorems/c16a7e76-b445-5be8-82b9-d13fe8f66a1b
-- title:
--   Geom: herm self real
-- statement:
--   The Geom construction uses the herm self real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L163-L168

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_f9.hex_1a.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_self_real
import Theorems.hex_26.hex_2f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_real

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.herm_self_real (p : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) p p = (((herm (Hpk k r) p p).re : ℝ) : ℂ) := by sorry
