-- Prove2me | Theorems.hex_ac.hex_66.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_esI_inj
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.esI_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:01.347623+00:00
-- url     : https://prove2.me/theorems/ac666883-bee2-5fc3-87c7-300399a53911
-- title:
--   Single Entry Hermitian Products: es I inj
-- statement:
--   The Single Entry Hermitian Products construction uses the es I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L56-L58

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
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
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.esI_inj {b c : Fin r} (h : esI k r b = esI k r c) : b = c := by sorry
