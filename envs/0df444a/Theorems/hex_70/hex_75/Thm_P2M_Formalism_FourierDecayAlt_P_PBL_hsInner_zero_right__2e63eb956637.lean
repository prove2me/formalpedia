-- Prove2me | Theorems.hex_70.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_hsInner_zero_right__2e63eb956637
-- name    : P2M_Formalism_FourierDecayAlt_P_PBL_hsInner_zero_right__2e63eb956637
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:45:40.808312+00:00
-- url     : https://prove2.me/theorems/707556e2-fb1e-5ce6-be81-c946a5107aab
-- title:
--   P2 M Formalism Fourier Decay Alt P PBL hs Inner zero right  2e63eb956637: P2 M Formalism Fourier Decay Alt P PBL hs Inner zero right  2e63eb956637
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBL hs Inner zero right  2e63eb956637 construction uses the P2 M Formalism Fourier Decay Alt P PBL hs Inner zero right  2e63eb956637 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L61-L64

import Definitions.hex_59.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CWConsPlus
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}

theorem P2M_Formalism_FourierDecayAlt_P_PBL_hsInner_zero_right__2e63eb956637 (A : Wq →L[ℂ] Wp) : B.hsInner A 0 = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBL».«hsInner_zero_right'» := P2M_Formalism_FourierDecayAlt_P_PBL_hsInner_zero_right__2e63eb956637
