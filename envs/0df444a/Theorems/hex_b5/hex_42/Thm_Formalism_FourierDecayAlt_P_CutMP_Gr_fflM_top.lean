-- Prove2me | Theorems.hex_b5.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_fflM_top
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.fflM_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:18.525481+00:00
-- url     : https://prove2.me/theorems/b5428272-2079-54f7-9a60-9ee7915f480d
-- title:
--   Gr: ffl M top
-- statement:
--   The Gr construction uses the ffl M top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L195-L197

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.fflM_top {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq))
    (i : Fin (r + 1)) (Dm : Set (Q.Mx k r)) : FFlM ⊤ k r z z' π π' i Dm = Q.FFl k r z z' π π' i Dm := by sorry
