-- Prove2me | Theorems.hex_d0.hex_12.Thm_Formalism_FourierDecayAlt_P_LatticeSummability_mfac_nonneg
-- name    : Formalism.FourierDecayAlt.P.LatticeSummability.mfac_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:54:03.915738+00:00
-- url     : https://prove2.me/theorems/d012753f-ab26-48d0-99f0-8a042b5192eb
-- title:
--   Lattice Summability: mfac nonneg
-- statement:
--   The Lattice Summability construction uses the mfac nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LatticeSummability.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LatticeSummability.lean#L12-L16

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_0b.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantIntegrals
import Definitions.hex_dd.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LatticeSummability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Function
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LatticeSummability
open Formalism.FourierDecayAlt.crystallineComparison

theorem Formalism.FourierDecayAlt.P.LatticeSummability.mfac_nonneg (K : ℕ) {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ mfac K L a := by sorry
