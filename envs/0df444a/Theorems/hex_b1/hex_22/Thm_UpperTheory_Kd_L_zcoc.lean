-- Prove2me | Theorems.hex_b1.hex_22.Thm_UpperTheory_Kd_L_zcoc
-- name    : UpperTheory.Kd.L.zcoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:52:50.30753+00:00
-- url     : https://prove2.me/theorems/b122590b-1792-525c-aeae-aab62ffd8cfe
-- title:
--   L: zcoc
-- statement:
--   The L construction uses the zcoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/RedTopCycM.lean#L190-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/RedTopCycM.lean#L190-L213

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_d2.hex_27.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_WcocEdge0
import Definitions.hex_e8.hex_94.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_Witalg
import Definitions.hex_25.hex_42.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IntCastEqZeroOfDvd
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ActWBOfInvariant
import Definitions.hex_48.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariantStatement
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_ec.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSetStatement
import Definitions.hex_76.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_RedTopCycM
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
open UpperTheory.Kd.L.Zc

theorem UpperTheory.Kd.L.zcoc :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [CharZero Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ)), Par l N c d gm → ∀ (A : ValuationSubring Ω), ((l : ℕ) : Ω) ∈ A.nonunits → ∀ (x : ZMod N) (w m n c₀ : ℕ), Odd w → 1 ≤ m → ∀ bB : (Ω ≃ₐ[ℚ] Ω) → X.Fn l, (∀ σ ∈ fixMu Ω (topMu l n m N), LiftB X l N w n c₀ (clsBmu X l n m N x c d (w + 2) gm σ) (bB σ)) → (∀ s z, bMid X l n m N bB s z ∈ X.B N l w) ∧ ∀ χ : (Ω ≃ₐ[ℚ] Ω) → (ZMod (l ^ (m + n)))ˣ, (∀ s, s (zt ε l (m + n)) = zt ε l (m + n) ^ (χ s : ZMod (l ^ (m + n))).val) → ∀ s t, Stab A s → ∀ z (φ₁ φ₂ φ₃ : HahnSeries ℚ Ω), IsThB X A N l n (bMid X l n m N bB (s * t) z) φ₁ → IsThB X A N l n (bMid X l n m N bB s z) φ₂ → IsThB X A N l n (bMid X l n m N bB t (z * (χ s)⁻¹)) φ₃ → ∀ r, CgA A l n (φ₁.coeff r) (φ₂.coeff r + s (φ₃.coeff r)) := by sorry
