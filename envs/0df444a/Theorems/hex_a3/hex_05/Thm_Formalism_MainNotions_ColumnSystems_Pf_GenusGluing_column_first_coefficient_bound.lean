-- Prove2me | Theorems.hex_a3.hex_05.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_first_coefficient_bound
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_first_coefficient_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:13:05.072223+00:00
-- url     : https://prove2.me/theorems/a3057722-fe98-5fe6-bf70-d188df8aa5e2
-- title:
--   Genus Gluing: column first coefficient bound
-- statement:
--   The Genus Gluing construction uses the column first coefficient bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L11-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L11-L62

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_first_coefficient_bound {a b' E0 Q Qj k N Y c N1 eps A0 : ℝ} (ha : 0 < a) (hQj0 : 0 < Qj) (hQ : Qj ≤ Q)
    (hN5 : E0 / a + Q / a ≤ eps) (hA0 : (a - E0) / Qj - 1 < A0) (hkb : k * b' ≤ a)
    (hHc : 1 * k ^ 3 * N * Q ^ 4 * c * Y ≤ b') (hN2 : 2 ≤ N) (hY1 : 1 ≤ Y) (heps2 : eps ≤ 1 / 2)
    (hepsk : 1 / k ≤ eps) (hk5 : 5 ≤ k) (hQ1 : 1 ≤ Q) (sq_level_le_degree : 2 * N1 + 3 ≤ k) (hN1 : 1 ≤ N1) (hc0 : 0 ≤ c) :
    0 < A0 ∧ 12 * c + 13 * k * N1 ^ 2 * Q * c ≤ 4 * (eps * A0) := by sorry
