-- Prove2me | Theorems.hex_8f.hex_58.Thm_Formalism_FourierDecayAlt_P_PBQ_properE
-- name    : Formalism.FourierDecayAlt.P.PBQ.properE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:04.442716+00:00
-- url     : https://prove2.me/theorems/8f583dcb-d5d4-5230-91a0-64041718f086
-- title:
--   PBQ: proper E
-- statement:
--   The PBQ construction uses the proper E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProperDomP.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProperDomP.lean#L12-L18

import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_50.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixLeviBlockThree
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBQ.properE {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq)
    (e : p + ρ = n) (Cs : Set (B.Mat k n)) (hCs : IsCompact Cs) :
    PartialBesselProperness.Proper Bj B0 e Cs (domP k n p B0.z B0.z') := by sorry
