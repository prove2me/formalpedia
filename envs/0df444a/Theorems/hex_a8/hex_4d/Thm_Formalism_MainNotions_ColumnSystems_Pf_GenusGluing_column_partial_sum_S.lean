-- Prove2me | Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_partial_sum_S
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_partial_sum_S
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:12:13.953114+00:00
-- url     : https://prove2.me/theorems/a84d5f0c-2622-52ed-90f4-106bbc306c39
-- title:
--   Genus Gluing: column partial sum S
-- statement:
--   The Genus Gluing construction uses the column partial sum S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L119-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L119-L129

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_partial_sum_S {s : ℕ} (σ : ℕ) (sg : Fin s → ℝ) {B N1 : ℝ} (hB : 0 ≤ B) (hs : (s : ℝ) ≤ N1)
    (h : ∀ l : Fin s, (l : ℕ) < σ → sg l ≤ B) :
    (∑ l : Fin s, (if (l : ℕ) < σ then sg l else 0)) ≤ N1 * B := by sorry
