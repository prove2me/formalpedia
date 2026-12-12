-- Prove2me | Theorems.hex_9b.hex_ea.Thm_GlobalTheory_FrameCoeff_exists_basis
-- name    : GlobalTheory.FrameCoeff.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:44.197026+00:00
-- url     : https://prove2.me/theorems/9bea6ccf-7486-5cbf-a153-b0e8d2ff1c90
-- title:
--   Frame Coeff: exists basis
-- statement:
--   The Frame Coeff construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoefficientsDescendFiniteFreeAffineOpen.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoefficientsDescendFiniteFreeAffineOpen.lean#L17-L35

import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoefficientsDescendFiniteFreeAffineOpen
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_ThetaReal_UnivBasis_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ValuesTorsion_exists_basis
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.FrameCoeff
variable {R R₁ : Type} [CommRing R] [CommRing R₁]

theorem GlobalTheory.FrameCoeff.exists_basis (ρ₁ : R →+* R₁) {d : ℕ} (b : Fin d → R₁)
    (hb : ∀ r : R₁, ∃! c : Fin d → R, r = ∑ l, ρ₁ (c l) * b l) :
    letI := ρ₁.toAlgebra; ∃ B : Module.Basis (Fin d) R R₁, ⇑B = b := by sorry
