-- Prove2me | Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
-- name    : Formalism.MainNotions.ColumnSystems.Pf.TransportedAlt.of_explicit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:43:38.585652+00:00
-- url     : https://prove2.me/theorems/9c2921a8-2859-51d2-bb6c-e47d1d9d95ef
-- title:
--   Transported Alt: of explicit
-- statement:
--   The Transported Alt construction uses the of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Transported.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Transported.lean#L52-L69

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.TransportedAlt.of_explicit {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (t0 : ℝ → ℝ) (t1 : ℝ → ℝ → ℝ)
    (t2 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc, 0 ≤ Cc → 1 ≤ C0 → t0 Cc ≤ C0 → 1 ≤ CE1 → 1 ≤ CE2 → 1 ≤ Cm →
      t1 Cc C0 ≤ CE1 → t1 Cc C0 ≤ CE2 → t1 Cc C0 ≤ Cm →
      1 ≤ CYb → 1 ≤ Cde → 1 ≤ Ck → 1 ≤ CD → 1 ≤ Cb →
      t2 Cc C0 CE1 CE2 Cm ≤ CYb → t2 Cc C0 CE1 CE2 Cm ≤ Cde → t2 Cc C0 CE1 CE2 Cm ≤ Ck →
      t2 Cc C0 CE1 CE2 Cm ≤ CD → t2 Cc C0 CE1 CE2 Cm ≤ Cb → P C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : TransportedAlt P := by sorry
