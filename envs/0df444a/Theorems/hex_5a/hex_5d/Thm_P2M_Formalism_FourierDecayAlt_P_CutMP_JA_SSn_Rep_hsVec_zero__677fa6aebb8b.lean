-- Prove2me | Theorems.hex_5a.hex_5d.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_hsVec_zero__677fa6aebb8b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_hsVec_zero__677fa6aebb8b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:20.828685+00:00
-- url     : https://prove2.me/theorems/5a5dc11a-f096-54b7-9e64-bb6ca3eeedf9
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep hs Vec zero  677fa6aebb8b: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep hs Vec zero  677fa6aebb8b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep hs Vec zero  677fa6aebb8b construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep hs Vec zero  677fa6aebb8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepAsm.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepAsm.lean#L37-L38

import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_hsVec_zero__677fa6aebb8b : B.hsVec (0 : Wq →L[ℂ] Wp) = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Rep».«hsVec_zero'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_hsVec_zero__677fa6aebb8b
