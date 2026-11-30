-- Prove2me | Theorems.hex_9b.hex_1e.Thm_Formalism_L2_Th1_Top_Inh_isFrameH_refl
-- name    : Formalism.L2.Th1.Top.Inh.isFrameH_refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:46:01.365462+00:00
-- url     : https://prove2.me/theorems/9b1e4a86-49d5-59fd-9c59-d7e105d272da
-- title:
--   Inh: is Frame H refl
-- statement:
--   The Inh construction uses the is Frame H refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/FourthPowerStandardLattice.lean#L95-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/FourthPowerStandardLattice.lean#L95-L108

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.Inh
open Formalism.L2.Th1.D
open Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual)

theorem Formalism.L2.Th1.Top.Inh.isFrameH_refl {l : ℕ} [Fact l.Prime] (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (ι : ℂ ≃+* ℂ_[l]) {n : Type} [Fintype n]
    [DecidableEq n] :
    IsFrameH σ ι (LinearEquiv.refl ℂ (Fin 4 × n → ℂ)) (1 : Matrix (Fin 4 × n) (Fin 4 × n) (MaximalUnramifiedExtension l))
      (1 : Matrix n n ℂ_[l]) := by sorry
