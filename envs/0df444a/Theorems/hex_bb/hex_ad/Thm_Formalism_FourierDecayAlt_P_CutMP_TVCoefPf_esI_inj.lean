-- Prove2me | Theorems.hex_bb.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCoefPf_esI_inj
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCoefPf.esI_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:44:03.245187+00:00
-- url     : https://prove2.me/theorems/bbadf904-459a-5080-89a7-db71464cacba
-- title:
--   TVCoef Pf: es I inj
-- statement:
--   The TVCoef Pf construction uses the es I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCoef.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCoef.lean#L23-L32

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_6d.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourTermExpansion
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCoef
import Theorems.hex_b2.hex_8e.Thm_AAInvW_esI_inj
import Theorems.hex_8e.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx4_esI_inj
import Theorems.hex_6d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx7_esI_inj
import Theorems.hex_e0.hex_a8.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_esI_inj
import Theorems.hex_96.hex_d6.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_esI_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.TVCoefPf
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.TVCoefPf.esI_inj (a b : Fin r) : esI k r a = esI k r b ↔ a = b := by sorry
