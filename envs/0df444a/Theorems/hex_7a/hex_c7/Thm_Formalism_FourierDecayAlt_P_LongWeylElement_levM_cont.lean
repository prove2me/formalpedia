-- Prove2me | Theorems.hex_7a.hex_c7.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_levM_cont
-- name    : Formalism.FourierDecayAlt.P.LongWeylElement.levM_cont
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T17:15:00.40424+00:00
-- url     : https://prove2.me/theorems/7ac7c584-e682-422d-8c13-6f39b11aab5a
-- title:
--   Long Weyl Element: lev M cont
-- statement:
--   The Long Weyl Element construction uses the lev M cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L96-L103

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_78.hex_52.Thm_Formalism_FourierDecayAlt_P_B2x2_levM_cont
import Theorems.hex_ec.hex_ea.Thm_Formalism_FourierDecayAlt_P_B2x9_levM_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement

theorem Formalism.FourierDecayAlt.P.LongWeylElement.levM_cont (k r' : ℕ) : Continuous (levM k r') := by sorry
