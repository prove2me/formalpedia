-- Prove2me | Theorems.hex_4d.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_sigma_iff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sigma_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:23:33.720157+00:00
-- url     : https://prove2.me/theorems/4def240f-a16e-5824-b594-01eb0a438caa
-- title:
--   Pf: sigma iff
-- statement:
--   The Pf construction uses the sigma iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L167-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L167-L175

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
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
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.sigma_iff (p : ℕ) (hp : 1 < p) (TT : Finset (Fin n')) (bT : Fin n' → ℕ) (a : ℕ) (b' Y La E0 : ℝ)
    (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    (i : ℕ) < (segData p TT bT a b' Y La E0 j).sigma ↔ (p : ℝ) ^ ((segDists TT j).get i) < (a : ℝ) / b' := by sorry
