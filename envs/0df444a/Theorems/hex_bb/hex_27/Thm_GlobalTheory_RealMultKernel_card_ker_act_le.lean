-- Prove2me | Theorems.hex_bb.hex_27.Thm_GlobalTheory_RealMultKernel_card_ker_act_le
-- name    : GlobalTheory.RealMultKernel.card_ker_act_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:51:53.113417+00:00
-- url     : https://prove2.me/theorems/bb27dfb6-e226-5e30-9834-5d5dc0cc0975
-- title:
--   Real Mult Kernel: card ker act le
-- statement:
--   The Real Mult Kernel construction uses the card ker act le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDiagNatCastSmul.lean#L50-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDiagNatCastSmul.lean#L50-L157

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteMonotoneGrowth
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_25.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultPullbackPolarizationClassStatement
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultIsogenyFiniteEtaleStatement
import Definitions.hex_9a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsMonoTensorEffectiveStatement
import Definitions.hex_fa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerNonvanishingStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfEventualPolynomialGrowthStatement
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDiagNatCastSmul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealMultKernel

theorem GlobalTheory.RealMultKernel.card_ker_act_le : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (X : Obj F 𝔠 (Sp Ω)), ∃ C : ℕ, ∀ (b : 𝓞 F) (k : ℕ), ((Algebra.norm ℤ b : ℤ) : Ω) ≠ 0 →
      IsTotPos (((k : F)) ^ 2 - (b : F) ^ 2) →
      Finite {y : 𝟙_ (Over (Sp Ω)) ⟶ X.A // y ≫ X.rm.act b = 1} ∧
      Nat.card {y : 𝟙_ (Over (Sp Ω)) ⟶ X.A // y ≫ X.rm.act b = 1} ≤ C * k ^ (2 * Module.finrank ℚ F) := by sorry
