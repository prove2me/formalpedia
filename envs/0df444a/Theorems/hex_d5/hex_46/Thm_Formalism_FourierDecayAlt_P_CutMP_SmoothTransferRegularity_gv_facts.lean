-- Prove2me | Theorems.hex_d5.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gv_facts
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gv_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:10:02.633125+00:00
-- url     : https://prove2.me/theorems/d5461eb8-a5fb-5975-a2b7-5b398dd9d85c
-- title:
--   Smooth Transfer Regularity: gv facts
-- statement:
--   The Smooth Transfer Regularity construction uses the gv facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConjugationAlgebraicHolds.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConjugationAlgebraicHolds.lean#L13-L31

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_2a.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationAlgebraicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix Polynomial
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gv_facts {k r : ℕ} {g : B.Mat k r} (hg : g ∈ B.GV k r) :
    g⁻¹ * g = 1 ∧ g * g⁻¹ = 1 ∧ Hpk k r * g = (g⁻¹)ᴴ * Hpk k r ∧ gᴴ * Hpk k r = Hpk k r * g⁻¹ := by sorry
