-- Prove2me | Theorems.hex_53.hex_4a.Thm_Formalism_FourierDecayAlt_P_PBASM_psd_of_tendsto
-- name    : Formalism.FourierDecayAlt.P.PBASM.psd_of_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:29.907368+00:00
-- url     : https://prove2.me/theorems/534a097c-23a2-5586-86e6-b7f40fa2e7a9
-- title:
--   PBASM: psd of tendsto
-- statement:
--   The PBASM construction uses the psd of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfParts.lean#L119-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfParts.lean#L119-L134

import Definitions.hex_2c.hex_ff.Def_Formalism_HermitianCurvature_ArchimedeanUniformConstantsCompactSupport
import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Definitions.hex_f8.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNormNonneg
import Definitions.hex_a5.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfLocal
import Definitions.hex_27.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopOfLocal
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_e5.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralFormulaPassesToLimits
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBASM.psd_of_tendsto {α : Type} (Y : Finset α) (k : ℕ → α → α → ℂ) (k0 : α → α → ℂ)
    (hk : ∀ n, TB.PSDOn Y (k n)) (hl : ∀ x y, Tendsto (fun n => k n x y) atTop (𝓝 (k0 x y))) :
    TB.PSDOn Y k0 := by sorry
