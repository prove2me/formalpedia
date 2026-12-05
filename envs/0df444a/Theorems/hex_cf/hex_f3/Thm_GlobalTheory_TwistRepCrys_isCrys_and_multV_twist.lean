-- Prove2me | Theorems.hex_cf.hex_f3.Thm_GlobalTheory_TwistRepCrys_isCrys_and_multV_twist
-- name    : GlobalTheory.TwistRepCrys.isCrys_and_multV_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:47.066007+00:00
-- url     : https://prove2.me/theorems/cff31596-c39c-5650-9b6d-22ae3b378225
-- title:
--   Twist Rep Crys: is Crys and mult V twist
-- statement:
--   The Twist Rep Crys construction uses the is Crys and mult V twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineTwistCrystallineCharacterJumpsShift.lean#L85-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineTwistCrystallineCharacterJumpsShift.lean#L85-L109

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisBasicTheoremsProof
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrankStatement
import Definitions.hex_17.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfWachMonoidal
import Definitions.hex_ac.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsJumpVOfInjective
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistRepCrys
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module

theorem GlobalTheory.TwistRepCrys.isCrys_and_multV_twist : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (V' : Type) [AddCommGroup V'] [Module ↥LL.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥LL.1 V'] [FiniteDimensional ↥LL.1 V'] (ρ' : Representation ↥LL.1 ↥(GK K) V') (χ : ↥(GK K) →* (↥LL.1)ˣ), IsTwistRep χ ρ ρ' → IsCrys (P.PD K) (charRep χ) → IsCrys (P.PD K) ρ → IsCrys (P.PD K) ρ' ∧ ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a b : ℤ), IsJumpV (P.PD K) (charRep χ) τ b → multV (P.PD K) ρ' τ (a + b) = multV (P.PD K) ρ τ a := by sorry
