-- Prove2me | Theorems.hex_61.hex_58.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_castM_castM__6ede65701b84
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_castM_castM__6ede65701b84
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:52.309197+00:00
-- url     : https://prove2.me/theorems/6158a1b0-3c07-5ee4-a784-f0ce01ace6ca
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH cast M cast M  6ede65701b84: P2 M Formalism Fourier Decay Alt P PBH cast M cast M  6ede65701b84
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH cast M cast M  6ede65701b84 construction uses the P2 M Formalism Fourier Decay Alt P PBH cast M cast M  6ede65701b84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastVCastV.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastVCastV.lean#L32-L34

import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem P2M_Formalism_FourierDecayAlt_P_PBH_castM_castM__6ede65701b84 {k a b d : ℕ} (h1 : a = b) (h2 : b = d) (g : B.Mat k a) :
    D.castM h2 (D.castM h1 g) = D.castM (h1.trans h2) g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«castM_castM'» := P2M_Formalism_FourierDecayAlt_P_PBH_castM_castM__6ede65701b84
