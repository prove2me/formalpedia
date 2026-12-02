-- Prove2me | Theorems.hex_99.hex_ec.Thm_GlobalTheory_CuspNet_transvMat_natCast_smul
-- name    : GlobalTheory.CuspNet.transvMat_natCast_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:23.992153+00:00
-- url     : https://prove2.me/theorems/99ecd5a1-ec1a-5a87-ad8a-6fe1c8ccc64a
-- title:
--   Cusp Net: transv Mat nat Cast smul
-- statement:
--   The Cusp Net construction uses the transv Mat nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L18-L28

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.CuspNet

theorem GlobalTheory.CuspNet.transvMat_natCast_smul {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (v : Fin r → E) (n : ℕ)
    (α : E) : transvMat G ((n : E) • v) α = transvMat G v ((n : E) ^ 2 * α) := by sorry
