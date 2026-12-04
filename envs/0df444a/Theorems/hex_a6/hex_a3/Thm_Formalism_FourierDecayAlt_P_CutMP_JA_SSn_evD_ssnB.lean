-- Prove2me | Theorems.hex_a6.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_ssnB
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.evD_ssnB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:19:13.939731+00:00
-- url     : https://prove2.me/theorems/a6a396b3-e0ed-56fc-9c42-c76975aa21d5
-- title:
--   SSn: ev D ssn B
-- statement:
--   The SSn construction uses the ev D ssn B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSn.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSn.lean#L66-L71

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.evD_ssnB (l : ℕ) (ρ π : M.Ty P) (q : Qp P.r P.TT) :
    evD P q (ssnB P l ρ π) = ssnV P l ρ π q := by sorry
