-- Prove2me | Theorems.hex_94.hex_5a.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
-- name    : P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:24.262984+00:00
-- url     : https://prove2.me/theorems/945a62cc-8abd-43f5-8ae7-2e07e135e193
-- title:
--   P2 M Formalism Fourier Decay Alt P Dx1 LZ zero mul  6f194a80257c: P2 M Formalism Fourier Decay Alt P Dx1 LZ zero mul  6f194a80257c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Dx1 LZ zero mul  6f194a80257c construction uses the P2 M Formalism Fourier Decay Alt P Dx1 LZ zero mul  6f194a80257c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L136-L137

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c (f : Op X) : (0 : Op X) * f = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Dx1».«LZ».«zero_mul'» := P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
