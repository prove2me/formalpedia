-- Prove2me | Theorems.hex_6f.hex_90.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_fibreCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.top_level_fibreCpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:43:58.945887+00:00
-- url     : https://prove2.me/theorems/6f90d2ef-0854-5171-95e3-ca6aaada2dbc
-- title:
--   GT: top level fibre Cpt
-- statement:
--   The GT construction uses the top level fibre Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L418-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L418-L438

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.GT.top_level_fibreCpt : FibreTopCpt := by sorry
