-- Prove2me | Theorems.hex_76.hex_28.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_lmulM_cont
-- name    : Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb.lmulM_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T14:43:36.380157+00:00
-- url     : https://prove2.me/theorems/762879b4-3ea8-4138-8125-dfbf07560a48
-- title:
--   Wb: lmul M cont
-- statement:
--   The Wb construction uses the lmul M cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RankOneEmbeddings.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RankOneEmbeddings.lean#L129-L132

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb.lmulM_cont (a : Mat k r) : Continuous (lmulM a : Mt k r → Mt k r) := by sorry
