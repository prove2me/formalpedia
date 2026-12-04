-- Prove2me | Theorems.hex_76.hex_50.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvScal_card_Icc_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvScal.card_Icc_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:33:10.64752+00:00
-- url     : https://prove2.me/theorems/76502276-2ee1-5619-b655-a1af6e8fa572
-- title:
--   Curv Scal: card Icc one
-- statement:
--   The Curv Scal construction uses the card Icc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvScal.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvScal.lean#L37-L37

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_4e.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvScal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvScal.card_Icc_one (n : ℕ) : (Finset.Icc 1 n).card = n := by sorry
