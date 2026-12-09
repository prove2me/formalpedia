-- Prove2me | Theorems.hex_a2.hex_a5.Thm_GlobalTheory_CuspFrom_OrbitThick_prod_norm_pos
-- name    : GlobalTheory.CuspFrom.OrbitThick.prod_norm_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:36:19.141324+00:00
-- url     : https://prove2.me/theorems/a2a59a25-2acf-5575-b1d7-109c14f3a5a2
-- title:
--   Orbit Thick: prod norm pos
-- statement:
--   The Orbit Thick construction uses the prod norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorant.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorant.lean#L103-L104

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.OrbitThick
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.CuspFrom.OrbitThick.prod_norm_pos {γ : E} (hγ : γ ≠ 0) : 0 < ∏ τ : X.Ψ, ‖τ.1 γ‖ ^ 2 := by sorry
