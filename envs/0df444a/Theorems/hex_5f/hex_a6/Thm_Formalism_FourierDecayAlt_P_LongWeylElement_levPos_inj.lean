-- Prove2me | Theorems.hex_5f.hex_a6.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_levPos_inj
-- name    : Formalism.FourierDecayAlt.P.LongWeylElement.levPos_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:25:02.921849+00:00
-- url     : https://prove2.me/theorems/5fa67f11-c1fe-4d29-ad4b-47f5e741666c
-- title:
--   Long Weyl Element: lev Pos inj
-- statement:
--   The Long Weyl Element construction uses the lev Pos inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L50-L53

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_c4.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_levPos_inj
import Theorems.hex_aa.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x9_S1_levPos_inj
import Theorems.hex_88.hex_0f.Thm_Formalism_FourierDecayAlt_P_B2x9_levPos_inj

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

theorem Formalism.FourierDecayAlt.P.LongWeylElement.levPos_inj (k r' : ℕ) : Function.Injective (levPos k 1 r') := by sorry
