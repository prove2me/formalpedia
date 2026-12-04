-- Prove2me | Theorems.hex_b1.hex_66.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_hpk_row
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre.hpk_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:55.851483+00:00
-- url     : https://prove2.me/theorems/b1666c67-b59c-56b8-8534-c9a409e942e6
-- title:
--   RRCentre: hpk row
-- statement:
--   The RRCentre construction uses the hpk row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L105-L112

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_1e.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRCentre
import Theorems.hex_76.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_row
import Theorems.hex_00.hex_77.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_row
import Theorems.hex_98.hex_a4.Thm_PI_UnitaryCorollaryDerivatives_DjC_hpk_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre.hpk_row (p j : Fin (2 * r + k + 1)) (hp : r ≤ p.val ∧ p.val ≤ r + k) :
    Hpk k r p j = if j = p then (if p.val = r + k then -1 else 1) else 0 := by sorry
