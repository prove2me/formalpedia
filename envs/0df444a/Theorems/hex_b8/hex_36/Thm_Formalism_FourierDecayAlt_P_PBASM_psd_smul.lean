-- Prove2me | Theorems.hex_b8.hex_36.Thm_Formalism_FourierDecayAlt_P_PBASM_psd_smul
-- name    : Formalism.FourierDecayAlt.P.PBASM.psd_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:07.07318+00:00
-- url     : https://prove2.me/theorems/b8368a18-8856-5c45-aca5-7eaa129cfe2d
-- title:
--   PBASM: psd smul
-- statement:
--   The PBASM construction uses the psd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositivityBoundOfActual.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositivityBoundOfActual.lean#L25-L38

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Theorems.hex_95.hex_c6.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_psd_smul
import Theorems.hex_2e.hex_8a.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_psd_smul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_8e.hex_ff.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_smul
import Theorems.hex_e2.hex_e7.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_B1_psd_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBASM.psd_smul {α : Type} (Y : Finset α) (k : α → α → ℂ) (a : ℝ) (ha : 0 ≤ a) (hk : TB.PSDOn Y k) :
    TB.PSDOn Y (fun x y => (a : ℂ) * k x y) := by sorry
