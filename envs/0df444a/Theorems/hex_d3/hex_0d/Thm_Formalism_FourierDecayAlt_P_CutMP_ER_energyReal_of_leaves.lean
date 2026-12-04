-- Prove2me | Theorems.hex_d3.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_energyReal_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.energyReal_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:53.923012+00:00
-- url     : https://prove2.me/theorems/d30d4dc3-e6ae-5ca3-a905-84015a5af50a
-- title:
--   ER: energy Real of leaves
-- statement:
--   The ER construction uses the energy Real of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L253-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L253-L291

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.ER.energyReal_of_leaves (hA : CapAdj) (hF : CapThFacts) (hSm : CVSmooth) (hCC : CVCC) (hSu : CVSupp)
    (hCg : CVCongr) (hCm : CVComm) (hB : BetaCongr) : EnergyReal := by sorry
