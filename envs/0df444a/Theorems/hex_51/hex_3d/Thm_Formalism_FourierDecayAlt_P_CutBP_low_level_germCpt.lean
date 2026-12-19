-- Prove2me | Theorems.hex_51.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_germCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.low_level_germCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:44:12.891575+00:00
-- url     : https://prove2.me/theorems/513d3dad-f762-5c71-a142-2ba32047ce72
-- title:
--   Cut BP: low level germ Cpt
-- statement:
--   The Cut BP construction uses the low level germ Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L518-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L518-L564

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
open GLG

theorem Formalism.FourierDecayAlt.P.CutBP.low_level_germCpt : GLGermCpt := by sorry
