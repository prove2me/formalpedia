-- Prove2me | Theorems.hex_d5.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_gen_loc
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.gen_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:45:11.10964+00:00
-- url     : https://prove2.me/theorems/d52c5594-7707-5401-8743-38a8df619d1b
-- title:
--   SA: gen loc
-- statement:
--   The SA construction uses the gen loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L72-L80

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.gen_loc {w : (DQ P).Pr} (hw : w ∈ (DQ P).gens P.TT) : w ∈ locSub P := by sorry
