-- Prove2me | Theorems.hex_4f.hex_61.Thm_P2M_GlobalTheory_T_coeff_eq_zero_of_evA_eq_zero_of_le_finrank__15ac5a7890ef
-- name    : P2M_GlobalTheory_T_coeff_eq_zero_of_evA_eq_zero_of_le_finrank__15ac5a7890ef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:28:42.653011+00:00
-- url     : https://prove2.me/theorems/4f6197f1-631f-58ed-bffb-92ca92465351
-- title:
--   P2 M Global Theory T coeff eq zero of ev A eq zero of le finrank  15ac5a7890ef: P2 M Global Theory T coeff eq zero of ev A eq zero of le finrank  15ac5a7890ef
-- statement:
--   The P2 M Global Theory T coeff eq zero of ev A eq zero of le finrank  15ac5a7890ef construction uses the P2 M Global Theory T coeff eq zero of ev A eq zero of le finrank  15ac5a7890ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrankStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrankStatement.lean#L9-L10

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqZeroOfEvAEqZeroOfLeFinrank
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_a1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqZeroOfEvAEqZeroOfLeFinrankStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_coeff_eq_zero_of_evA_eq_zero_of_le_finrank__15ac5a7890ef : ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] (d q : ℕ) (x : Fin d → A) (hx : ∀ i, IsNilpotent (x i)) (J : Ideal A), Function.Surjective (MvPolynomial.aeval (R := K) x) → (∀ i, x i ^ q ∈ J) → q ^ d ≤ Module.finrank K (A ⧸ J) → ∀ f : MvPowerSeries (Fin d) K, evA K x hx f = 0 → ∀ α : Fin d →₀ ℕ, α.degree < q → coeff α f = 0 := by sorry

alias «GlobalTheory».«T».«coeff_eq_zero_of_evA_eq_zero_of_le_finrank'» := P2M_GlobalTheory_T_coeff_eq_zero_of_evA_eq_zero_of_le_finrank__15ac5a7890ef
