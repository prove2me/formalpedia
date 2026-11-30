-- Prove2me | Theorems.hex_aa.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthogonal_lattice_decomposition
-- name    : ReciprocityTheory.ChartRestriction.G.FD.orthogonal_lattice_decomposition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:21:19.782719+00:00
-- url     : https://prove2.me/theorems/aab34445-e584-4e9f-8ce5-61ac0d014a2d
-- title:
--   FD: orthogonal lattice decomposition
-- statement:
--   The FD construction uses the orthogonal lattice decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/OrthogonalLatticeDecomposition.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/OrthogonalLatticeDecomposition.lean#L10-L28

import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_23.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalLatticeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]

theorem ReciprocityTheory.ChartRestriction.G.FD.orthogonal_lattice_decomposition : ProjectionAlongComplement (E := E) := by sorry
