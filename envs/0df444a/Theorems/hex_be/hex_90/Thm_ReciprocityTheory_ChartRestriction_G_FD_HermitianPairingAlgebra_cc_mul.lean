-- Prove2me | Theorems.hex_be.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_cc_mul
-- name    : ReciprocityTheory.ChartRestriction.G.FD.HermitianPairingAlgebra.cc_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:15:27.382221+00:00
-- url     : https://prove2.me/theorems/be9090b4-9a59-4c83-bfc3-58963dd240f4
-- title:
--   Hermitian Pairing Algebra: cc mul
-- statement:
--   The Hermitian Pairing Algebra construction uses the cc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/HermitianPairingAlgebra.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/HermitianPairingAlgebra.lean#L15-L16

import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_87.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianPairingAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.HermitianPairingAlgebra

theorem ReciprocityTheory.ChartRestriction.G.FD.HermitianPairingAlgebra.cc_mul (a b : E) : cc (a * b) = cc a * cc b := by sorry
