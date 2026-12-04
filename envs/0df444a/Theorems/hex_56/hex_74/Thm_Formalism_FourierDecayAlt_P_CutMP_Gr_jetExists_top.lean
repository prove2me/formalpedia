-- Prove2me | Theorems.hex_56.hex_74.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_jetExists_top
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.jetExists_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:19.306982+00:00
-- url     : https://prove2.me/theorems/567458d6-bb71-5164-82ba-09d9166ed9ab
-- title:
--   Gr: jet Exists top
-- statement:
--   The Gr construction uses the jet Exists top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L111-L113

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.jetExists_top (r : ℕ) (TT : ℝ) (u : MA.Qp r TT → ℂ) (hu : u ∈ smSubM r TT ⊤) (q : MA.Qp r TT) :
    ∃ g : MA.SmQ r TT, JetEq ⊤ q g.1 u := by sorry
