-- Prove2me | Theorems.hex_6a.hex_df.Thm_GlobalTheory_CuspFrom_OrbitThick_prod_lower_of_ne
-- name    : GlobalTheory.CuspFrom.OrbitThick.prod_lower_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:39:49.505525+00:00
-- url     : https://prove2.me/theorems/6adf90ec-a2f2-5984-a282-de4f72729648
-- title:
--   Orbit Thick: prod lower of ne
-- statement:
--   The Orbit Thick construction uses the prod lower of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorant.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlowOrbitFirstMinimumOfIsotropicFlowMajorant.lean#L106-L119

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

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

theorem GlobalTheory.CuspFrom.OrbitThick.prod_lower_of_ne {y : Frame X.Ψ r}
    (hcs : ∀ (τ : X.Ψ) (v w : Fin r → ℂ), ‖hermC τ.1 X.Gm v w‖ ^ 2 ≤ X.maj y τ v * X.maj y τ w)
    {ξ v : Fin r → E} (hξ : ξ ∈ X.Λ) (hv : v ∈ X.Λ) (h : herm X.Gm v ξ ≠ 0) :
    ∏ τ, X.c τ ^ 2 ≤ (∏ τ, X.c τ * X.maj y τ (Data.emb τ.1 v)) *
      ((∏ τ : X.Ψ, ‖τ.1 (X.den : E)‖ ^ 2) * ∏ τ, X.c τ * X.maj y τ (Data.emb τ.1 ξ)) := by sorry
