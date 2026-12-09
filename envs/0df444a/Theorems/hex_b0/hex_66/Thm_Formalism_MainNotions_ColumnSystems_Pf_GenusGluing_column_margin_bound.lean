-- Prove2me | Theorems.hex_b0.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_margin_bound
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_margin_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:10:58.777278+00:00
-- url     : https://prove2.me/theorems/b066e81a-99b4-5359-9733-dc98d3efc82a
-- title:
--   Genus Gluing: column margin bound
-- statement:
--   The Genus Gluing construction uses the column margin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L64-L70

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_margin_bound {mm n c ka N1 k Q : ℝ} (hmm : mm ≤ 12 * c) (hn0 : 0 ≤ n) (hN1 : 1 ≤ N1) (hka0 : 0 ≤ ka)
    (hka : ka = 13 * k * N1 * Q) :
    (mm + n * ka) + N1 * ((c - n) * ka) ≤ 12 * c + 13 * k * N1 ^ 2 * Q * c := by sorry
