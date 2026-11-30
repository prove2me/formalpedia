-- Prove2me | Theorems.hex_ab.hex_f1.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_herm_smul_left__eda3d1954a4c
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_FD_herm_smul_left__eda3d1954a4c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:15:29.849852+00:00
-- url     : https://prove2.me/theorems/abf1ce8a-4fb2-5e96-a9da-dee208e93f07
-- title:
--   P2 M Reciprocity Theory Chart Restriction G FD herm smul left  eda3d1954a4c: P2 M Reciprocity Theory Chart Restriction G FD herm smul left  eda3d1954a4c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G FD herm smul left  eda3d1954a4c construction uses the P2 M Reciprocity Theory Chart Restriction G FD herm smul left  eda3d1954a4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/DiscrMulHermitianIntegral.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/DiscrMulHermitianIntegral.lean#L10-L18

import Definitions.hex_ed.hex_9d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MmatMulVec
import Definitions.hex_00.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DiscrMulHermitianIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex Module Matrix
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_ReciprocityTheory_ChartRestriction_G_FD_herm_smul_left__eda3d1954a4c {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (c : E) (x y : Fin r → E) :
    herm G (c • x) y = c * herm G x y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«FD».«herm_smul_left'» := P2M_ReciprocityTheory_ChartRestriction_G_FD_herm_smul_left__eda3d1954a4c
