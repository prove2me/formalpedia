-- Prove2me | Theorems.hex_bf.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeibOps_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfLeibOps_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:57:10.007847+00:00
-- url     : https://prove2.me/theorems/bf5c5c31-8990-523c-8b3b-9328c0e81e97
-- title:
--   Cut BP: nf Leib Ops of
-- statement:
--   The Cut BP construction uses the nf Leib Ops of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibOps.lean#L120-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibOps.lean#L120-L193

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_44.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.nfLeibOps_of (hE : NFLeibExp) : NFLeibOps := by sorry
