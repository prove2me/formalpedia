-- Prove2me | Theorems.hex_d2.hex_f2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_pnorm_nonneg__75c4bf50b1f4
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_pnorm_nonneg__75c4bf50b1f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:00.965519+00:00
-- url     : https://prove2.me/theorems/d2f26c12-07b6-5d91-98c1-9bd3bed51f78
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections pnorm nonneg  75c4bf50b1f4: P2 M Reciprocity Theory Chart Restriction G Pullback Sections pnorm nonneg  75c4bf50b1f4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections pnorm nonneg  75c4bf50b1f4 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections pnorm nonneg  75c4bf50b1f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L41-L43

import Definitions.hex_5b.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SubMul
import Definitions.hex_51.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SubMulPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_pnorm_nonneg__75c4bf50b1f4 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (la : Wt X.Ψ r)
    (P : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) : 0 ≤ X.pnorm la P x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«pnorm_nonneg'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_pnorm_nonneg__75c4bf50b1f4
