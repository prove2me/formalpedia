-- Prove2me | Theorems.hex_58.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_kap_toSm_smul
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.kap_toSm_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:44:38.617207+00:00
-- url     : https://prove2.me/theorems/58d69983-5ee1-5a87-a4d0-b2230fdc7035
-- title:
--   JA: kap to Sm smul
-- statement:
--   The JA construction uses the kap to Sm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKap.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKap.lean#L20-L45

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.kap_toSm_smul (c : ℂ) (u : MA.Qp P.r P.TT → ℂ) :
    MA.toSm P (fun q => c * u q) = c • MA.toSm P u := by sorry
