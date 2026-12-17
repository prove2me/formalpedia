-- Prove2me | Theorems.hex_b6.hex_91.Thm_P2M_GlobalTheory_PolDeg_TautBaseModel_val____torus_12fd3addc76b
-- name    : P2M_GlobalTheory_PolDeg_TautBaseModel_val____torus_12fd3addc76b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:54.248434+00:00
-- url     : https://prove2.me/theorems/b691252f-9a19-5eb5-b929-442e86fa2986
-- title:
--   P2 M Global Theory Pol Deg Taut Base Model val    torus 12fd3addc76b: P2 M Global Theory Pol Deg Taut Base Model val    torus 12fd3addc76b
-- statement:
--   The P2 M Global Theory Pol Deg Taut Base Model val    torus 12fd3addc76b construction uses the P2 M Global Theory Pol Deg Taut Base Model val    torus 12fd3addc76b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L105-L109

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_48.hex_c7.Thm_GlobalTheory_MatchRigid_IsTransport_torus
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)

theorem P2M_GlobalTheory_PolDeg_TautBaseModel_val____torus_12fd3addc76b (b : o →+* W) (r : ℕ) (u : Γ((𝟙_ (Over (Sp W))).left, ⊤)ˣ)
    (β : LinearMap.BilinForm ℤ (Fin r → ℤ)) (hβ : ∀ a a', β a a' = β a' a) (a a' : Fin r → ℤ) (z J)
    (hJ : Good (TautBase.torus b r u β hβ).M.L z J) :
    val ((TautBase.torus b r u β hβ).τ₀ a a') (𝟙 _) z J = gm (𝟙 _) z ⊤ (u ^ β a a') := by sorry

alias «GlobalTheory».«PolDeg».«TautBaseModel».«val_τ₀_torus» := P2M_GlobalTheory_PolDeg_TautBaseModel_val____torus_12fd3addc76b
