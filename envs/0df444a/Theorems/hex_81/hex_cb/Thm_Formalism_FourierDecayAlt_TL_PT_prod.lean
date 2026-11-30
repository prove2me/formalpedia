-- Prove2me | Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
-- name    : Formalism.FourierDecayAlt.TL.PT.prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:46:08.306261+00:00
-- url     : https://prove2.me/theorems/81cb8776-e350-4d46-a541-cde6651e3e5e
-- title:
--   PT: prod
-- statement:
--   The PT construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L86-L109

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.TL.PT.prod (ε Y : ℂ) (l : List (A × A × A)) :
    PT l.length (fun s => (l.map fun x => (!![algebraMap ℂ A (Y + ε * s) + x.1, -x.2.1; x.2.2, 0] :
      Matrix (Fin 2) (Fin 2) A)).prod 0 0) (algebraMap ℂ A (ε ^ l.length)) ∧
    PT l.length (fun s => (l.map fun x => (!![algebraMap ℂ A (Y + ε * s) + x.1, -x.2.1; x.2.2, 0] :
      Matrix (Fin 2) (Fin 2) A)).prod 1 0) 0 := by sorry
