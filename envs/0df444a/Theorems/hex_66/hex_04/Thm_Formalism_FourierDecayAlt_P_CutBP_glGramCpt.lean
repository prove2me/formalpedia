-- Prove2me | Theorems.hex_66.hex_04.Thm_Formalism_FourierDecayAlt_P_CutBP_glGramCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.glGramCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:01:07.077551+00:00
-- url     : https://prove2.me/theorems/6604c480-3985-50dc-b0e8-1d421f2df19d
-- title:
--   Cut BP: gl Gram Cpt
-- statement:
--   The Cut BP construction uses the gl Gram Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptManual.lean#L486-L547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptManual.lean#L486-L547

import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptDefs
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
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
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.glGramCpt : GLGramCpt := by sorry
