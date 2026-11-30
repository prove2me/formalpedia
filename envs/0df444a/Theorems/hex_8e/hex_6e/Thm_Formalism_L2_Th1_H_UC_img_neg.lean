-- Prove2me | Theorems.hex_8e.hex_6e.Thm_Formalism_L2_Th1_H_UC_img_neg
-- name    : Formalism.L2.Th1.H.UC.img_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:00:16.534101+00:00
-- url     : https://prove2.me/theorems/8e6e3a59-c820-55dc-949f-fb6b3c9453cc
-- title:
--   UC: img neg
-- statement:
--   The UC construction uses the img neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/SelfDualCovolumeProof.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/SelfDualCovolumeProof.lean#L15-L23

import Definitions.hex_68.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DiagIntegrable
import Definitions.hex_02.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SelfDualCovolumeProof
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.UC
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.UC.img_neg (Λ : AddSubgroup V) : imgLat ((LinearEquiv.neg ℂ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) Λ = Λ := by sorry
