-- Prove2me | Theorems.hex_8f.hex_b2.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_add__75dcaac8774d
-- name    : P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_add__75dcaac8774d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:29.003826+00:00
-- url     : https://prove2.me/theorems/8fb26dfb-7e33-5159-9006-84bbfe52df04
-- title:
--   P2 M Formalism Fourier Decay Alt P Wirtinger Operators ZOp add  75dcaac8774d: P2 M Formalism Fourier Decay Alt P Wirtinger Operators ZOp add  75dcaac8774d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Wirtinger Operators ZOp add  75dcaac8774d construction uses the P2 M Formalism Fourier Decay Alt P Wirtinger Operators ZOp add  75dcaac8774d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L84-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L84-L99

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_add__75dcaac8774d {T S : (MJ j → E) → MJ j → E} (hT : ZOp T) (hS : ZOp S) :
    ZOp (fun h Z => T h Z + S h Z) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WirtingerOperators».«ZOp».«add'» := P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_add__75dcaac8774d
