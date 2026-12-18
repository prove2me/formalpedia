-- Prove2me | Theorems.hex_71.hex_f9.Thm_GlobalTheory_LowDat_Quot_exists_datum
-- name    : GlobalTheory.LowDat.Quot.exists_datum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:52:29.217482+00:00
-- url     : https://prove2.me/theorems/71f94659-ae1a-5a59-b7ab-0c1ca2f205ab
-- title:
--   Quot: exists datum
-- statement:
--   The Quot construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L305-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L305-L471

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PEqQOfNeg
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_00.hex_22.Thm_GlobalTheory_CM_SelfDualDatum_exists_datum
import Theorems.hex_35.hex_23.Thm_GlobalTheory_KeyKa_ConnFamTest_exists_datum
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_b9.hex_92.Thm_GlobalTheory_ShFam_Amb_exists_datum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.Quot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowDat.Quot.exists_datum (D : Datum H) (Z P L' : Type) [AddCommGroup Z] [Module (𝓞 E) Z] [AddCommGroup P] [Module (𝓞 E) P]
    [AddCommGroup L'] [Module (𝓞 E) L'] (k : Z →ₗ[ℤ] P) (i : P →ₗ[ℤ] D.La) (f : P →ₗ[ℤ] L')
    (ia : ∀ (a : 𝓞 E) x, i (a • x) = a • i x) (fa : ∀ (a : 𝓞 E) x, f (a • x) = a • f x)
    (hk : Function.Injective k) (hi : Function.Injective i) (hf : Function.Surjective f)
    (hkf : ∀ y, f y = 0 ↔ ∃ x, k x = y) (hP : ∀ y, (∀ z, D.EF y (i (k z)) = 0) ↔ ∃ x, i x = y)
    (sat : ∀ (n : ℕ) (x : D.La), n ≠ 0 → (∃ y, i (k y) = n • x) → ∃ y, i (k y) = x) :
    ∃ (D' : Datum H) (e : L' ≃ₗ[𝓞 E] D'.La), (∀ x y, D'.EF (e (f x)) (e (f y)) = D.EF (i x) (i y)) ∧
      D'.p = D.p - Module.finrank (𝓞 E) Z ∧ D'.q = D.q - Module.finrank (𝓞 E) Z := by sorry
