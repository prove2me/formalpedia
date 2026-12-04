-- Prove2me | Theorems.hex_b2.hex_cc.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_isLocalPoint_to_standard
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocalPoint_to_standard
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:37.243675+00:00
-- url     : https://prove2.me/theorems/b2cc4274-f9ca-508a-9a73-64e2cc72e9cc
-- title:
--   Form Norm Sum Identities: is Local Point to standard
-- statement:
--   The Form Norm Sum Identities construction uses the is Local Point to standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L9-L21

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocalPoint_to_standard (r : ℕ) (g : ℝ) (hg : 0 < g) :
    ∀ (b : ℕ) (P : C.LPt), (∀ x ∈ P, 1 ≤ x.1 ∧ x.2 ≠ 0) → ∀ x ∈ D.toStd r g b P, 1 ≤ x.1 ∧ x.2 ≠ 0
  := by sorry
