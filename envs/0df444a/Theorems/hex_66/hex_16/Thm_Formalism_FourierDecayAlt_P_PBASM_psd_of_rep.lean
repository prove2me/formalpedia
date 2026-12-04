-- Prove2me | Theorems.hex_66.hex_16.Thm_Formalism_FourierDecayAlt_P_PBASM_psd_of_rep
-- name    : Formalism.FourierDecayAlt.P.PBASM.psd_of_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:00.03939+00:00
-- url     : https://prove2.me/theorems/6616e34b-7e10-5168-a2f4-4aa4e6346d95
-- title:
--   PBASM: psd of rep
-- statement:
--   The PBASM construction uses the psd of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositivityBoundOfActual.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositivityBoundOfActual.lean#L16-L23

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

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

theorem Formalism.FourierDecayAlt.P.PBASM.psd_of_rep {α ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Y : Finset α)
    (U : ι → α → H) (K : α → α → ℂ) (hK : ∀ x y, K x y = ∑ k, inner ℂ (U k y) (U k x)) : TB.PSDOn Y K := by sorry
